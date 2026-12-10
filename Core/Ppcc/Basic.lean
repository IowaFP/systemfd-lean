import Core.Ty
import Core.Term
import Core.Typing
import Core.Metatheory.Inversion

import Core.Infer.Kind
import Core.Infer.KindSound
import Core.Util
import Common.Vec
import Core.Ppcc.Constants

open LeanSubst

namespace Core.Ppcc


/-

Motivation:
Given a set of "named" equations:
e1 : a = b,
e2 : F a = F d
e3 : a = F d

We need to be able to do 2 things:
1. Check if the set of equations are consistent
  - Consistent meaning two different datatypes are never derived to be equal (we don't want Int ~ Bool)
2. When posed a question (an equation), such as, d = F d, be able to answer either:
   - The equation does not hold, or;
   - The equation does holds and give an explanation (a term) why they are equal

Standard techniques are insufficient because there is no notion of an explanation; (2) above.
as during the path compression in union-find DS, the explanations are essentially lost.

-/

structure Node (G : GlobalEnv) (Δ : KindEnv) where
  payload : (T : Ty) × (K : Kind) ×' (G&Δ ⊢ T : K)

@[simp, grind =]
def Node.ty (n : Node G Δ) : Ty := n.payload.1
@[simp, grind =]
def Node.kind (n : Node G Δ) : Kind := n.payload.2.1


structure EqGraphNode (G : GlobalEnv) (Δ : KindEnv) (Γ : TyEnv) where
  parent : Nat × Ty × Kind

  payload : Node G Δ -- TODO: inline Node

  parent_rel : (t : Term) ×' (G&Δ, Γ ⊢ t : (payload.ty ~[payload.kind]~ parent.2.1))

@[simp, grind =]
def EqGraphNode.ty (n : EqGraphNode G Δ Γ) : Ty := n.payload.ty
@[simp, grind =]
def EqGraphNode.kind (n : EqGraphNode G Δ Γ) : Kind := n.payload.kind
@[simp, grind =]
def EqGraphNode.parent_ty (n : EqGraphNode G Δ Γ) : Ty := n.parent.2.1
@[simp, grind =]
def EqGraphNode.parent_kind (n : EqGraphNode G Δ Γ) : Kind := n.parent.2.2
@[simp, grind =]
def EqGraphNode.parent_idx (n : EqGraphNode G Δ Γ) : Nat := n.parent.1


instance {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} : Repr (EqGraphNode G Δ Γ) where
  reprPrec n _ := "⟨" ++  repr n.ty ++ " , "  ++ repr n.kind ++ " , " ++ Std.Format.sbracket (Nat.repr n.parent_idx ++ " , " ++ repr n.parent_ty) ++  "⟩"


structure EqGraph (G : GlobalEnv) (Δ : KindEnv) (Γ : TyEnv) where
  nodes : List (EqGraphNode G Δ Γ)
  equiv_class_count : Nat

  /-- Validity for parent nodes -/
  -- parent index is less than the length of the nodes
  parent_lt : ∀ {i}, (h : i < nodes.length) -> nodes[i].parent_idx < nodes.length

  parent_idx_lt : ∀{i}, (h : i < nodes.length) -> nodes[i].parent_idx ≤ i

  /-- parent kind is equal to the node kind -/
  parent_kind_eq : ∀{i}, (h : i < nodes.length) -> nodes[i].parent_kind = nodes[i].kind

  /-- all the nodes a unique -/
  unique_nodes : ∀{i j}, (hi : i < nodes.length) -> (hj : j < nodes.length) -> i ≠ j -> nodes[i].ty ≠ nodes[j].ty


def EqGraph.Wf {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (eG : EqGraph G Δ Γ) :=
  eG.equiv_class_count == ((eG.nodes.zipIdx).filter (λ n => n.1.parent_idx == n.2)).length

instance {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} : Repr (EqGraph  G Δ Γ) where
  reprPrec g _ := g.nodes.repr 0

instance instMembershipTyEqGraph {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} : Membership Ty (EqGraph G Δ Γ) where
  mem eG T := List.elem T (eG.nodes.map (·.ty))

def EqGraph.elem_node {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (n : Node G Δ)(eG : EqGraph G Δ Γ) : Bool :=
  List.elem n.ty (eG.nodes.map (λ n => n.ty))

def EqGraph.empty {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} : EqGraph G Δ Γ
  := { nodes := [], equiv_class_count := 0, parent_lt := nofun, parent_idx_lt := nofun, parent_kind_eq := nofun
     , unique_nodes := nofun }

def EqGraph.push {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv}(eG : EqGraph G Δ Γ) (n : Node G Δ) : EqGraph G Δ Γ :=
  if h : eG.elem_node n
  then eG
  else let new_node := {
         parent := (eG.nodes.length, n.ty, n.kind),
         payload := n,
         parent_rel := ⟨refl! n.ty, by apply Typing.refl; apply n.payload.2.2⟩
         }
       { nodes := eG.nodes ++ [new_node]
       , equiv_class_count := eG.equiv_class_count + 1
       , parent_lt := by
          intro i h1;
          simp;
          simp only [List.length_append] at h1; simp at h1;
          rw[List.getElem_append]
          split
          case _ h => have lem := eG.parent_lt (i := i) h; simp [EqGraphNode.parent_idx] at lem; omega
          case _ h =>
            have lem : i = eG.nodes.length := by omega
            subst lem; simp [new_node]
       , parent_idx_lt := by
           intro i h1
           simp;
           simp only [List.length_append] at h1; simp at h1
           rw[List.getElem_append]
           split
           case _ h => apply  eG.parent_idx_lt h
           case _ h =>
             have lem : i = eG.nodes.length := by omega
             subst lem; simp [new_node]
       , parent_kind_eq := by
            intro i h1;
            rw[List.getElem_append]
            split
            case _ h => apply eG.parent_kind_eq h
            case _ h =>
              have lem : i = eG.nodes.length := by rw[List.length_append] at h1; simp at h1; omega
              subst i; simp[new_node]; congr; simp; simp
        , unique_nodes := by
          intro i_idx j_idx hi hj ne

          cases Nat.decLt i_idx eG.nodes.length
          case _ =>
            have lemi : i_idx = eG.nodes.length := by simp at hi; omega
            subst lemi; simp;
            cases Nat.decLt j_idx eG.nodes.length
            case _ =>
              have lemj : j_idx = eG.nodes.length := by simp at hj; omega
              subst lemj; simp; omega
            case _ =>
              rw[List.getElem_append_left (by grind)]; simp [elem_node] at h;
              replace h := h (eG.nodes[j_idx]) (by simp)
              simp [new_node]; intro hi; apply h; symm at hi; apply hi
          case _ =>
            rw[List.getElem_append_left (by grind)]
            cases Nat.decLt j_idx eG.nodes.length
            case _ h =>
              have lemj : j_idx = eG.nodes.length := by simp at hj; omega
              subst lemj; simp; clear h;
              simp [elem_node] at h; replace h := h eG.nodes[i_idx] (by simp);
              intro hi; rw[hi] at h; simp [new_node] at h
            case _ =>
              rw[List.getElem_append_left (by grind)];
              apply eG.unique_nodes
              apply ne
        }

/-- create an eq class for all the subterms of the type T -/
def EqGraph.push_ty {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv}(eG : EqGraph G Δ Γ) (T : Ty) : Option (EqGraph G Δ Γ)
 := T.subterms.foldlM (λ acc T => do
      match h : T.infer_kind G Δ  with
      | some K =>
        have lem := infer_kind_sound h
        acc.push (⟨T, K, lem⟩)
      | none => none) eG

theorem EqGraph.push_makes_node {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} {eG eG' : EqGraph G Δ Γ}
  {T : Ty} {K : Kind} {j : G&Δ ⊢ T : K} :
  (eG.push ⟨T, K, j⟩) = eG' ->
  T ∈ eG'
  := by
  unfold EqGraph.push;
  split <;> (intro h; rw[<-h])
  · assumption
  · unfold instMembershipTyEqGraph; simp

def EqGraph.get_rep_aux {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ)
  (T1 : Ty) (i : Nat) (h : i < eG.nodes.length) :
  Option ((Nat) × (T2 : Ty) × (K : Kind) × (t : Term) ×' G&Δ, Γ ⊢ t : (T1 ~[K]~ T2)) := do
    let n := eG.nodes[i]
    have lem1 := eG.parent_kind_eq h
    have lem3 := eG.parent_idx_lt h
    have lem4 := n.parent_rel.2
    if h2 : n.parent_idx == i && n.ty == T1
    then
      by simp at h2;
         rcases h2 with ⟨h2a, h2b⟩
         apply some ⟨i, n.parent.2.1, n.kind, n.parent_rel.1,
               by rw[<-lem1]; rw[<-h2b]; rw[lem1]; simp [n, Node.ty] at lem4; simp [n, Node.ty]; apply lem4⟩
    else
      if h2' : n.parent_idx < i && n.ty == T1
      then { by
      simp at h2'; rcases h2' with ⟨e1, e2⟩
      let ih := EqGraph.get_rep_aux wf eG n.parent_ty n.parent_idx
                        (by unfold EqGraphNode.parent_idx; omega)
      match ih with
      | some ⟨i, T3, k, η, ih⟩ =>
        if h3 : n.kind == k
          then
            simp at h3; simp [Node.kind] at lem4; simp only [e2, h3] at lem4;
            have lem5 := EqGraph.seq G wf Δ Γ n.parent_rel.1 η k T1 n.parent_ty T3 lem4 ih
            rcases lem5 with ⟨η', j⟩
            apply some ⟨i, T3, k, η', j⟩
          else apply none
      | none => apply none }
      else none

/-- Get the representative node if the type exists -/
def EqGraph.get_rep {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ) (T1 : Ty) :
  Option (Nat × (T2 : Ty) × (K : Kind) × (t : Term) ×' G&Δ, Γ ⊢ t : (T1 ~[K]~ T2)) := do
  let i <- eG.nodes.findIdx? (·.ty == T1)
  if h1 : (i < eG.nodes.length)
  then let ⟨ip, repT, K, c, j⟩ <- EqGraph.get_rep_aux wf eG T1 i h1
       if h2 : ip < eG.nodes.length
       then if h3 : (eG.nodes[ip]'h2).ty == (eG.nodes[ip]'h2).parent_ty && ((eG.nodes[ip]'h2).ty == repT && (eG.nodes[ip]'h2).parent_idx == ip)
            then return ⟨ip, repT, K, c, j⟩
            else none
       else none
  else none

/-- Get equivalence class for a particular type -/
def EqGraph.get_eq_class {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ) (T1 : Ty) :
  List (EqGraphNode G Δ Γ) := do
  match eG.get_rep wf T1 with
  | some ⟨_, T, _, _, _⟩ =>
    eG.nodes.filter (λ n => match eG.get_rep wf n.ty with
    | some ⟨_, T', _, _, _⟩ => T == T'
    | none => false)
  | none => []


/-- Merges two equivalence classes for given types, if they belong to the same class it fails -/
def EqGraph.union {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ) (K : Kind)
  (T1 : Ty) (T2 : Ty) (t : Term) (j : G&Δ, Γ ⊢ t : (T1 ~[K]~ T2)) : Option (EqGraph G Δ Γ)
:= do
  let i1 <- eG.nodes.findIdx? (·.ty == T1) -- Maybe • 3
  let i2 <- eG.nodes.findIdx? (·.ty == T2) -- 6
  match h1 : eG.nodes[i1]?, h2 : eG.nodes[i2]? with
  | some n1, some n2 => do
    let ⟨ip1, rep_T1, K1, η1, j1⟩ <- eG.get_rep wf T1 -- Maybe • 3
    let ⟨ip2, rep_T2, K2, η2, j2⟩ <- eG.get_rep wf T2 -- Maybe • 1
    match h3 : eG.nodes[ip1]?, h4 : eG.nodes[ip2]? with
    | some p1n, some p2n =>
    if ip1 == ip2
    then none -- both T1 and T2 are already in the same eq class should never happen
    else
      if h : ip1 < ip2 && (ip2 < eG.nodes.length && (K1 == K2 && (n2.kind == K1 && (n1.kind == K1
         && (K == K1 && (p1n.ty == rep_T1 && (p1n.kind == K1 && (p2n.ty == rep_T2 && (p2n.kind == K2 && rep_T1 != rep_T2)))))))))
      then
        -- pT2 == T2 == T1 == pT1
        -- symm η2 ; (symm t ; η1)
        let new_node : EqGraphNode G Δ Γ := {
          parent := (ip1, rep_T1, K1)
          payload := p2n.payload
          parent_rel :=
            let ⟨symm_t, j'⟩ := EqGraph.symm G wf Δ Γ t K T1 T2 j
            let ⟨symm_η2, j2'⟩ := EqGraph.symm G wf Δ Γ η2 K2 T2 rep_T2 j2
            let ⟨symm_t_η1, j⟩ := EqGraph.seq G wf Δ Γ symm_t η1 K T2 T1 rep_T1 j'
                         (by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, ne11⟩; subst e5; subst e6; apply j1)
            let ⟨symm_η2_symm_t_η1, j⟩ := EqGraph.seq G wf Δ Γ symm_η2 symm_t_η1 K2 rep_T2 T2 rep_T1 j2'
                         (by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3; apply j)
            ⟨symm_η2_symm_t_η1, by
              simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3
              simp only [Node.ty, e10, Node.kind, e9]; apply j⟩ }
        some { nodes := eG.nodes.set ip2 new_node
             , equiv_class_count := eG.equiv_class_count - 1
             , parent_lt := by
                 intro i h1;
                 simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3
                 simp;
                 have lem := List.getElem_mem h1
                 have lem2 := List.mem_or_eq_of_mem_set lem
                 cases lem2
                 case inl h =>
                   rw[List.mem_iff_getElem] at h;
                   rcases h with ⟨n, h', e11⟩
                   rw[<-e11]; apply eG.parent_lt
                 case inr h => simp only [h, new_node]; omega
             , parent_idx_lt := by
                  intro i h1;
                  simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3
                  simp;
                  have lem := List.getElem_set h1
                  simp only [lem]; split;
                  case _ e => simp only [new_node]; omega
                  case _ => apply parent_idx_lt
             , parent_kind_eq := by
                  intro i h1
                  simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3
                  simp;
                  have lem := List.getElem_mem h1
                  have lem2 := List.mem_or_eq_of_mem_set lem
                  cases lem2
                  case inl h =>
                   rw[List.mem_iff_getElem] at h;
                   rcases h with ⟨n, h', e11⟩
                   rw[<-e11]; apply eG.parent_kind_eq
                  case inr h' => rw[h']; simp only [new_node, e10]
             , unique_nodes := by
                intro i_idx j_idx hi hj ne
                rw[List.getElem?_eq_some_iff] at h3 h4;
                rcases h3 with ⟨_, h3⟩; rcases h4 with ⟨_, h4⟩
                have ih := @eG.unique_nodes i_idx j_idx (by grind) (by grind) ne
                have lemi := List.getElem_set hi
                have lemj := List.getElem_set hj
                simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3
                cases Nat.decEq ip2 i_idx
                case _ ni =>
                  cases Nat.decEq ip2 j_idx
                  case _ nj =>
                    rw[ite_cond_eq_false (h := by grind)] at lemi
                    rw[ite_cond_eq_false (h := by grind)] at lemj
                    rw[lemi, lemj]; apply ih
                  case _ nj =>
                    rw[ite_cond_eq_false (h := by grind)] at lemi
                    rw[ite_cond_eq_true (h := by grind)] at lemj
                    subst nj; rw[lemj, lemi]; simp only [new_node, EqGraphNode.ty]; rw[h4] at ih
                    apply ih
                case _ ni =>
                  subst ni;
                  rw[ite_cond_eq_true (h := by grind)] at lemi
                  rw[ite_cond_eq_false (h := by grind)] at lemj
                  rw[lemi, lemj]; simp only [new_node, EqGraphNode.ty]; rw[h4] at ih; apply ih
             }

      else if h : ip2 < ip1 && (ip1 < eG.nodes.length && (K1 == K2 && (n2.kind == K1 && (n1.kind == K1
              && (K == K1 && (p1n.ty == rep_T1 && (p1n.kind == K1 && (p2n.ty == rep_T2 && (p2n.kind == K2 && rep_T1 != rep_T2)))))))))
        then
        -- pT1 == T1 == T2 == pT2
        -- sym η1 ; t ; η2
         let new_node : EqGraphNode G Δ Γ := {
           parent := (ip2, rep_T2, K2)
           payload := p1n.payload
           parent_rel :=
            let ⟨symm_η1, j'⟩ := EqGraph.symm G wf Δ Γ η1 K1 T1 rep_T1 j1

            let ⟨t_η2, j⟩ := EqGraph.seq G wf Δ Γ t η2 K T1 T2 rep_T2 j
                         (by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩;
                             subst e5; subst e7; subst e9; subst e3; subst e6; apply j2)
            let ⟨symm_η1_t_η2, j⟩ := EqGraph.seq G wf Δ Γ symm_η1 t_η2 K rep_T1 T1 rep_T2
                         (by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩;
                             subst e5; subst e7; subst e9; subst e3; subst e6; apply j')
                         (by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩;
                             subst e5; subst e7; subst e9; subst e3; subst e6; apply j)
            ⟨symm_η1_t_η2, by
              simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e9; subst e3;
              simp only [Node.ty, Node.kind, e8, e7]; apply j⟩ }
         some { nodes := eG.nodes.set ip1 new_node
              , equiv_class_count := eG.equiv_class_count - 1
              , parent_lt := by
                  intro i h1;
                  simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e9; subst e3
                  simp;
                  have lem := List.getElem_mem h1
                  have lem2 := List.mem_or_eq_of_mem_set lem
                  cases lem2
                  case inl h =>
                    rw[List.mem_iff_getElem] at h;
                    rcases h with ⟨n, h', e11⟩
                    rw[<-e11]; apply eG.parent_lt
                  case inr h => simp only [h, new_node]; omega
              , parent_idx_lt := by
                  intro i h1;
                  simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e9; subst e3
                  simp;
                  have lem := List.getElem_set h1
                  simp [lem]
                  split;
                  case _ e => simp only [new_node]; omega
                  case _ => apply parent_idx_lt
              , parent_kind_eq := by
                  intro i h1
                  simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e9; subst e3
                  simp;
                  have lem := List.getElem_mem h1
                  have lem2 := List.mem_or_eq_of_mem_set lem
                  cases lem2
                  case inl h =>
                   rw[List.mem_iff_getElem] at h;
                   rcases h with ⟨n, h', e11⟩
                   rw[<-e11]; apply eG.parent_kind_eq
                  case inr h' => rw[h']; simp only [new_node, e8]
              , unique_nodes := by
                 intro i_idx j_idx hi hj ne
                 rw[List.getElem?_eq_some_iff] at h3 h4;
                 rcases h3 with ⟨_, h3⟩; rcases h4 with ⟨_, h4⟩
                 have ih := @eG.unique_nodes i_idx j_idx (by grind) (by grind) ne
                 have lemi := List.getElem_set hi
                 have lemj := List.getElem_set hj
                 simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩; subst e5; subst e6; subst e3
                 cases Nat.decEq ip1 i_idx
                 case _ ni =>
                   cases Nat.decEq ip1 j_idx
                   case _ nj =>
                    rw[ite_cond_eq_false (h := by grind)] at lemi
                    rw[ite_cond_eq_false (h := by grind)] at lemj
                    rw[lemi, lemj]; apply ih
                   case _ nj =>
                    rw[ite_cond_eq_false (h := by grind)] at lemi
                    rw[ite_cond_eq_true (h := by grind)] at lemj
                    subst nj; rw[lemj, lemi]; simp only [new_node, EqGraphNode.ty]; rw[h3] at ih
                    apply ih
                 case _ ni =>
                  subst ni;
                  rw[ite_cond_eq_true (h := by grind)] at lemi
                  rw[ite_cond_eq_false (h := by grind)] at lemj
                  rw[lemi, lemj]; simp only [new_node, EqGraphNode.ty]; rw[h3] at ih; apply ih
              }
        else none
    | _, _ => none
  | _, _ => none


partial def EqGraph.process_equation (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv) (eG : EqGraph G Δ Γ) (K : Kind) :
  (T1 : Ty) -> (T2 : Ty) -> ((t : Term) ×' G&Δ, Γ ⊢ t : (T1 ~[K]~ T2)) -> Option (EqGraph G Δ Γ)
| (.app A1 B1), (.app A2 B2), ⟨c, j3⟩ => do

  let eG' <-
     do match hA1 : A1.infer_kind G Δ, hA2 : A2.infer_kind G Δ, hB1 : B1.infer_kind G Δ, hB2 : B2.infer_kind G Δ with
        | some (KA1a -:> KA1b), some (KA2a -:> KA2b), some KB1, some KB2 =>
          if h : KA1a == KA2a && KA1b == KA2b && KA1a == KB1 && KA2a == KB2 && K == KA1b
          then
            have jA1 := infer_kind_sound hA1
            have jA2 := infer_kind_sound hA2
            have jB1 := infer_kind_sound hB1
            have jB2 := infer_kind_sound hB2
            by simp at h; rcases h with ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩; subst e1; subst e2; subst e3; subst e4; subst e5
               apply do let ⟨c1, j_c1⟩ := EqGraph.app_prj_fst G Δ Γ c KA1a K A1 A2 B1 B2 jA1 jA2 jB1 jB2 j3
                        let eG <- EqGraph.process_equation G wf Δ Γ eG (KA1a -:> K) A1 A2 ⟨c1, j_c1⟩
                        let ⟨c2, j_c2⟩ := EqGraph.app_prj_snd G Δ Γ c KA1a K A1 A2 B1 B2 jA1 jA2 jB1 jB2 j3
                        EqGraph.process_equation G wf Δ Γ eG KA1a B1 B2 ⟨c2, j_c2⟩
          else none
        | _, _, _, _ => none
  let ⟨ip1, rep_T1, K1, η1, j1⟩ <- EqGraph.get_rep wf eG' (.app A1 B1) -- Maybe • 3
  let ⟨ip2, rep_T2, K2, η2, j2⟩ <- eG'.get_rep wf (.app A2 B2) -- Maybe • 1
  if ip1 == ip2 && rep_T1 == rep_T2
    then return eG'
    else eG'.union wf K (.app A1 B1) (.app A2 B2) c j3
-- TODO : Ditto for -:>

| T1, T2, ⟨c, j3⟩ => do
  let i1 <- eG.nodes.findIdx? (·.ty == T1)
  let i2 <- eG.nodes.findIdx? (·.ty == T2)
  let ⟨ip1 ,rep_T1, Kp1, c1, jc1⟩ <- eG.get_rep wf T1
  let ⟨ip2 ,rep_T2, Kp2, c2, jc2⟩ <- eG.get_rep wf T2

  if ip1 == ip2 && rep_T1 == rep_T2 then return eG
  else
  let clsT1 := eG.get_eq_class wf T1
  let clsT2 := eG.get_eq_class wf T2
  let p := (clsT1.flatMap (λ a => List.map (Prod.mk a) clsT2)).filter (λ (n1, n2) => n1.ty != T1 || n2.ty != T2)
  let (p_app, _) := p.partition (λ (n1, n2) => n1.ty.is_app && n2.ty.is_app)

  let eG' <- p_app.foldlM (init := eG) (λ acc (n1, n2) => do
      let ⟨_, pT1, K1, η1, j1⟩ <- acc.get_rep wf n1.ty
      let ⟨_, pT2, K2, η2, j2⟩ <- acc.get_rep wf n2.ty
      if pT1 == pT2 then return acc
      else if h : K1 == K2 && (K == K1 && (Kp1 == K && (Kp2 == K && (rep_T1 == pT1 && rep_T2 == pT2))))
        then
          by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6⟩;
             subst K1; subst K2; subst Kp1; subst Kp2; subst pT1; subst pT2
             apply do
               -- η1 ; symm c1; c; c2; symm η2
               let ⟨symm_η2, symm_j2⟩ := EqGraph.symm G wf Δ Γ η2 K n2.ty rep_T2 j2
               let ⟨symm_c1, symm_jc1⟩ := EqGraph.symm G wf Δ Γ c1 K T1 rep_T1 jc1
               let ⟨c2_symm_η2, j⟩ := EqGraph.seq G wf Δ Γ c2 symm_η2 K T2 rep_T2 n2.ty jc2 symm_j2
               let ⟨c_c2_symm_η2, j⟩ := EqGraph.seq G wf Δ Γ c c2_symm_η2 K T1 T2 n2.ty j3 j
               let ⟨symm_c1_c_c2_symm_η2, j⟩ := EqGraph.seq G wf Δ Γ symm_c1 c_c2_symm_η2 K rep_T1 T1 n2.ty symm_jc1 j
               let ⟨η1_symm_c1_c_c2_symm_η2, j⟩ := EqGraph.seq G wf Δ Γ η1 symm_c1_c_c2_symm_η2 K n1.ty rep_T1 n2.ty j1 j
               acc.process_equation G wf Δ Γ K n1.ty n2.ty ⟨η1_symm_c1_c_c2_symm_η2, j⟩
        else none)


  let ⟨ip1, pT1, _, _, _⟩ <- eG'.get_rep wf T1
  let ⟨ip2, pT2, _, _, _⟩ <- eG'.get_rep wf T2
  if ip1 == ip2 && pT1 == pT2 then return eG'
  else eG'.union (wf := wf) K T1 T2 c j3

/-- traverses over the structure and replaces variables with their representative elements -/
def EqGraph.get_rep_view {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ) :
  (T1 : Ty) -> Option ((T2 : Ty) × (K : Kind) × (t : Term) ×' G&Δ, Γ ⊢ t : (T1 ~[K]~ T2))
| .var v1 => do
  let T1 := t#v1
  match eG.nodes.findIdx? (·.ty == T1) with
  | some i =>
    if h1 : (i < eG.nodes.length)
    then let ⟨_, rep_T, K, c, j⟩ <- EqGraph.get_rep_aux wf eG T1 i h1
         return ⟨rep_T, K, c, j⟩
    else none
  | none =>
    -- it is possible that var is not in eG, so its in its own equivalence class
    match h : Δ[v1]? with
      | some K => return ⟨t#v1, K, refl! t#v1, by apply Typing.refl; apply Kinding.var h⟩
      | none => none

| .app A B => do

  let ⟨rep_T1, K1, c1, j1⟩ <- eG.get_rep_view wf A
  let ⟨rep_T2, K2, c2, j2⟩ <- eG.get_rep_view wf B
  match h1 : A.infer_kind G Δ, h2 : B.infer_kind G Δ with
  | some (K1a -:> K), some K1b =>
     if h : K1a == K1b && ((K1 == K1a -:> K) && K2 == K1b)
     then
       by simp at h; rcases h with ⟨e1, e2, e3⟩; subst e1; subst e2; subst e3
          let ⟨η, j⟩ := EqGraph.appc G wf Δ Γ c1 c2 K2 K A rep_T1 B rep_T2 j1 j2
          apply some ⟨(rep_T1 • rep_T2), K, η, j⟩
     else none
  |_, _ => none
| .arrow A B => do
  let ⟨rep_T1, K1, c1, j1⟩ <- eG.get_rep_view wf A
  let ⟨rep_T2, K2, c2, j2⟩ <- eG.get_rep_view wf B
  match h1 : A.infer_kind G Δ, h2 : B.infer_kind G Δ with
  | some K1a, some K1b =>
     if h : K1 == K1a && (K2 == K1b && (K1 == ★ && K2 == ★))
     then
       by simp at h; rcases h with ⟨e1, e2, e3, e4⟩; subst e1 e2 e3 e4
          let ⟨η, j⟩ := EqGraph.arrowc G wf Δ Γ c1 c2 A rep_T1 B rep_T2 j1 j2
          apply some ⟨(rep_T1 -:> rep_T2), ★, η, j⟩
     else none
  |_, _ => none
| T => do
  let i <- eG.nodes.findIdx? (·.ty == T)
  if h1 : (i < eG.nodes.length)
  then let ⟨_, rep_T, K, c, j⟩ <- EqGraph.get_rep_aux wf eG T i h1
       return ⟨rep_T, K, c, j⟩
  else none

def EqGraph.get_rep_view_or_same {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ)
  (T1 : Ty) : Option ((T2 : Ty) × (K : Kind) × (t : Term) ×' G&Δ, Γ ⊢ t : (T1 ~[K]~ T2))
:= match eG.get_rep_view wf T1 with
   | some τ => τ
   | none => match h : T1.infer_kind G Δ with
    | some K => return ⟨T1, K, refl! T1, by apply Core.Typing.refl; apply infer_kind_sound h⟩
    | none => none

def EqGraph.ask (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv) (eG : EqGraph G Δ Γ) (K : Kind) :
  (T1 : Ty) -> (T2 : Ty) -> Option ((t : Term) ×' G&Δ, Γ ⊢ t : (T1 ~[K]~ T2))
 | TA1 -:> TB1, TA2 -:> TB2 =>
   if h : K == ★ then
   do
   let ⟨tA1A2, jA1A2⟩ <- EqGraph.ask G wf Δ Γ eG ★ TA1 TA2
   let ⟨tB1B2, jB1B2⟩ <- EqGraph.ask G wf Δ Γ eG ★ TB1 TB2
   by simp at h; subst h; apply some (EqGraph.arrowc G wf Δ Γ tA1A2 tB1B2 TA1 TA2 TB1 TB2 jA1A2 jB1B2)
   else none
 | .app TA1 TB1, .app TA2 TB2 => do
   let Karr1 <- TA1.infer_kind G Δ
   let Karr2 <- TA2.infer_kind G Δ
   let KArg1 <- TB1.infer_kind G Δ
   let KArg2 <- TB2.infer_kind G Δ

   if h : Karr1 == Karr2 && (KArg1 == KArg2 && (KArg1 -:> K) == Karr1)
   then
     let ⟨tA1A2, jA1A2⟩ <- EqGraph.ask G wf Δ Γ eG (KArg1 -:> K) TA1 TA2
     let ⟨tB1B2, jB1B2⟩ <- EqGraph.ask G wf Δ Γ eG KArg1 TB1 TB2
     by simp at h; rcases h with ⟨e1, e2, e3⟩; subst e1 e2 e3
        apply some (EqGraph.appc G wf Δ Γ tA1A2 tB1B2 KArg1 K TA1 TA2 TB1 TB2 jA1A2 jB1B2)
   else none

 | T1, T2 => do
  let ⟨repv_T1, K1, η1, η1_j⟩ <- eG.get_rep_view wf T1
  let ⟨repv_T2, K2, η2, η2_j⟩ <- eG.get_rep_view wf T2

  if h : K == K1 && (repv_T1 == repv_T2 && K1 == K2)
  then -- T1 == repv_T1 == T2
    by simp at h; rcases h with ⟨e1, e2, e3⟩; subst e1 e2 e3
       let ⟨symm_η2, j2'⟩ := EqGraph.symm G wf Δ Γ η2 K T2 repv_T1 η2_j
       apply some (EqGraph.seq G wf Δ Γ η1 symm_η2 K T1 repv_T1 T2 η1_j j2')
  else  -- try harder for var ~ app or var ~ A -> B cases

  let ⟨ip1, pT1, K1', η1', η1_j'⟩ <- eG.get_rep wf repv_T1
  let ⟨ip2, pT2, K2', η2', η2_j'⟩ <- eG.get_rep wf repv_T2
  let p1n <- eG.nodes[ip1]?
  let p2n <- eG.nodes[ip2]?
  if h : ip1 == ip2 && (pT1 == pT2 && (K == K1 && (K1 == K2 && (K1' == K2' && K == K1'))))
  then  -- same class
      -- T1 == repv_T1 == pT1 == pT2 == repv_T2 == T2
      --    η1         η1'     ;      symm η2'    symm η2
      by simp at h; rcases h with ⟨e1, e2, e3, e4, e5, e6⟩; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
         let ⟨symm_η2', j2'⟩ := EqGraph.symm G wf Δ Γ η2' K repv_T2 pT1 η2_j'
         let ⟨symm_η2, j1'⟩ := EqGraph.symm G wf Δ Γ η2 K T2 repv_T2  η2_j
         let ⟨symm_η2'_symm_η2, j⟩ := EqGraph.seq G wf Δ Γ symm_η2' symm_η2 K pT1 repv_T2 T2 j2' j1'
         let ⟨η1_η1', j1⟩ := EqGraph.seq G wf Δ Γ η1 η1' K T1 repv_T1 pT1 η1_j η1_j'
         apply some (EqGraph.seq G wf Δ Γ η1_η1' symm_η2'_symm_η2 K T1 pT1 T2 j1 j)
    else  -- different class
      none

-- Rebuild the graph to saturage equalities. This saturation process is not (/cannot be) done during process_equation above
-- partial becuase we cannot yet prove that this really reacges a fixed point.
partial def EqGraph.rebuild {G : GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : EqGraph G Δ Γ) : Option (EqGraph G Δ Γ) := do
  let addedEqn := false
  let eG' <- eG.nodes.foldrM (init := eG) (λ n acc => do

    -- go over each of the nodes in the equality graph
    -- and check if n and the other node's equiv class are syntactically the same
    let ns := eG.nodes

    ns.foldrM (init := acc) (λ n' acc' => do
      if n'.ty == n.ty then return acc' -- if they are the same node, do nothing
      else
      let ⟨n'_rep, K', c', j'⟩ <- acc'.get_rep_view_or_same wf n'.ty
      let ⟨n_rep, K, c, j⟩ <- acc'.get_rep_view_or_same wf n.ty

      if h : n'_rep == n_rep && K == K' then
        by simp at h; rcases h with ⟨e1, e2⟩; subst e1; subst e2
           let ⟨symm_c', symm_j'⟩ := EqGraph.symm G wf Δ Γ c' K n'.ty n'_rep j'
           let ⟨c_symm_c', c_symm_c'_j⟩ := EqGraph.seq G wf Δ Γ c symm_c' K n.ty n'_rep n'.ty j symm_j'
           let addedEqn := true
           apply acc'.process_equation G wf Δ Γ K n.ty n'.ty ⟨c_symm_c', c_symm_c'_j⟩
      else return acc')
    )

    if addedEqn then
    EqGraph.rebuild wf eG'
    else return eG'

end Core.Ppcc
