import Core.Term
import Core.Ty
import Core.Ty.Match
import Core.Global
import Core.Typing
import Core.Metatheory
import Core.Metatheory.Inversion

import Core.Ppcc.Basic
import Core.Infer
import Core.Ty.Unify

import Core.Util

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.FinsetOps

open LeanSubst
open Lilac

namespace Core.Synth

inductive SynthTerm (G : GlobalEnv) (Δ : KindEnv) : TyEnv -> Kind -> Ty -> Term -> Prop where
-- Coercions
| refl  :
  G&Δ ⊢ A : K ->
  SynthTerm G Δ Γ K (A ~[K]~ A) (refl! A)
| sym   :
  SynthTerm G Δ Γ K (A ~[K]~ B) c ->
  t = (Term.cast (t#0 ~[K]~ A⟨Ren.succ Ty⟩) c (refl! A)) ->
  SynthTerm G Δ Γ K (B ~[K]~ A) t
| trans :
  SynthTerm G Δ Γ K (A ~[K]~B) c1 ->
  SynthTerm G Δ Γ K (B ~[K]~ C) c2 ->
  t = (Term.cast (A⟨Ren.succ Ty⟩ ~[K]~ t#0) c2 $ Term.cast (A⟨Ren.succ Ty⟩ ~[K]~ t#0) c1 (refl! A)) ->
  SynthTerm G Δ Γ K (A ~[K]~ C) t
| fst_app {K' : Kind}:
  SynthTerm G Δ Γ K ((A1 • B1) ~[K]~ (A2 • B2)) c ->
  SynthTerm G Δ Γ (K' -:> K) (A1 ~[K' -:> K]~ A2) (prj[0] c)
| snd_app {K' : Kind}:
  SynthTerm G Δ Γ K ((A1 • B1) ~[K]~ (A2 • B2)) c ->
  SynthTerm G Δ Γ K' (A2 ~[K]~ B2) (prj[1] c)
| fst_arr {K : Kind}:
  SynthTerm G Δ Γ ★ ((A1 -:> B1) ~[★]~ (A2 -:> B2)) c ->
  SynthTerm G Δ Γ K (A1 ~[K]~ A2) (prj[0] c)
| snd_arr {K : Kind}:
  SynthTerm G Δ Γ ★ ((A1 -:> B1) ~[★]~ (A2 -:> B2)) c ->
  SynthTerm G Δ Γ K (A2 ~[K]~ B2) (prj[1] c)

| var  {i : Nat} :
  Γ[i]? = some (A ~[K]~ B) ->
  SynthTerm G Δ Γ K (A ~[K]~ B) #i
| global  {x : String}
  {As : Vec Ty na} {Bs : Vec Ty nb} {Ks : Vec Kind nc} {Cs : Vec Term nc}:
  lookup x G = some (.openm x ⟨na, Ks1, nb, Ks2, nc, Ts, R⟩) ->
  (∀ i : Fin na, G&Δ ⊢ As[i] : Ks1[i]) -> -- conjure universal tys
  (∀ i : Fin nb, G&Δ ⊢ Bs[i] : Ks2[i]) -> -- conjure existential tys
  (∀ i : Fin nc, SynthTerm G Δ (Bs.list ++ As.list ++ Γ) Ks[i] Ts[i] Cs[i]) ->
  SynthTerm G Δ Γ K R' (inst! x As Bs ts)
| inst {x : String} {na nb nc : Nat} {Ks1 : Vec Kind na} {Ks2 : Vec Kind nb}
  {As : Vec Ty na} {Bs : Vec Ty nb} {Ts Ts': Vec Ty nc} {Ks : Vec Kind nc} {ts : Vec Term nc} {R' R : Ty} :
  Ks = Vec.replicate nc ★ ->
  R' = R[List.map su (As.list ++ Bs.list).reverse ++ Subst.id Ty] ->
  Ts' = Ts[List.map su (As.list ++ Bs.list).reverse ++ Subst.id Ty] ->
  lookup x G = some (.octor x ⟨na, Ks1, nb, Ks2, nc, Ts, R⟩) ->
  (∀ i : Fin na, G&Δ ⊢ As[i] : Ks1[i]) -> -- conjure universal tys
  (∀ i : Fin nb, G&Δ ⊢ Bs[i] : Ks2[i]) -> -- conjure existential tys
  (∀ i : Fin nc, SynthTerm G Δ Γ Ks[i] Ts'[i] ts[i]) ->
  SynthTerm G Δ Γ K R' (inst! x As Bs ts.to)

theorem Vec.sum_le {e : Core.Term} {vs : Vec Core.Term n}:
  e ∈ vs ->
  e.size < (vs.map (·.size)).sum + 1
:= by
  intro h
  induction h
  simp; omega
  case _ ih => simp; omega

theorem Vec.fun_sum_le {e : Core.Term} {vs : Fun.Vec Core.Term n}:
  e ∈ vs.to ->
  e.size < (Fun.Vec.to (Core.Term.size <$> vs)).sum + 1
:= by
  intro h
  replace h := Vec.sum_le h
  have lem : (Vec.map (fun x => x.size) vs.to) = (Fun.Vec.to (Core.Term.size <$> vs)) := by
    apply Vec.ext_get; intro i
    simp [Vec.get_to]
  simp [<-lem]; apply h


theorem synth_type_sound (wf : ⊢ G):
  SynthTerm G Δ Γ K T c ->
  G&Δ,Γ ⊢ c : T
| .refl j =>
  Typing.refl j
| @SynthTerm.sym _ _ _ _ A B c _ j e => by
  have lem := synth_type_sound wf j
  replace lem1 := terms_have_star_types wf lem
  cases lem1; case _ lem1a lem1b =>
  subst e
  apply Typing.cast (K := K)
  · apply Kinding.eq;
    apply Kinding.var; simp;
    apply Kinding.weaken;
    assumption
  · apply lem
  · simp; apply Typing.refl
    replace lem := terms_have_star_types wf lem
    cases lem; assumption
  · simp
| .inst (Ks := Ks) (Ks1 := Ks1) (As := As) (Ks2 := Ks2) (Bs := Bs) (Ts := Ts) (Ts' := Ts') (ts := ts) (R := R) j1 j2 j3 j4 j5 j6 j7 => by

  replace j4 := EntryWf.from_lookup wf j4
  cases j4; case _ j4 j8 =>
  cases j4; case _ h1 h2 h3 h4 h5 =>
  apply Typing.spctor (Ks1 := Ks1) (Ks2 := Ks2) (Ts := Ts) (R := R)
                      (Ts' := Ts[List.map su (As.list ++ Bs.list).reverse ++ Subst.id Ty])
                      (R' := T)
  · simp [lookup_spine_type]; simp [j8, Entry.spine_type];
  · rfl
  · apply j2
  · apply j5
  · apply j6
  · intro i; replace j7 := j7 i;
    have e : ts.to i = ts[i] := by apply Vec.to_get_elem
    rw [<-e] at j7; replace j7 := synth_type_sound wf j7; grind
  · simp; simp [lookup_ctor?, j8, Entry.ctor?]; simp [Ty.data?] at h5;
    split at h5 <;> try simp at h5
    case _ h6 =>
    simp [h6]
  · simp; sorry -- should be constructible from the fact that R is the return type of the spine
  simp

| .global _ _ _ _ => sorry
| _ => sorry

termination_by
  c.size
decreasing_by
  subst e; simp
  simp; apply Vec.fun_sum_le; simp [<-Vec.get_to]; apply Vec.getElem_mem

def EqGraph.process_ty_no_infer (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv)
 (eG : Ppcc.EqGraph G Δ Γ) (t : Term) (T : Ty) (j : G&Δ, Γ ⊢ t : T) :
 Option (Ppcc.EqGraph G Δ Γ) := do
  match h2 : T with
  | (T1 ~[K]~ T2) => do
        let ⟨i1, rep_T1, K1, _ , _⟩ <- eG.get_rep wf T1
        let ⟨i2, rep_T2, K2, _, _⟩ <- eG.get_rep wf T2
        if rep_T1 == rep_T2
        then return eG
        else if h : K1 == K2 && K2 == K
        then by {
          simp at h; rcases h with ⟨e1, e2⟩; subst K1; subst K2
          subst T;
          let eG' := eG.process_equation G wf Δ Γ K T1 T2 ⟨t, j⟩
          apply (eG'.map (·.rebuild wf)).join  }
        else none
  | _ => return eG


def EqGraph.process_ty (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv)
 (eG : Ppcc.EqGraph G Δ Γ) (t : Term) (T : Ty) :
 Option (Ppcc.EqGraph G Δ Γ) := do
 match t0h : t.infer_type G Δ Γ with -- Cheating?
 | some T' =>
   if he : T == T' then
     by { have lem0 := infer_type_sound wf t0h
          simp at he; subst he
          apply EqGraph.process_ty_no_infer G wf Δ Γ eG t T lem0
        }
   else none
 | none => none

def EqGraph.process_tyenv (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv) :
  Option (Ppcc.EqGraph G Δ Γ)
  := do let init <- G.foldlM (init := Ppcc.EqGraph.empty) (λ acc g => match g with
          | .data _ s _ _ => acc.push_ty gt#s
          | _ => acc)
        let eG <- Γ.foldlM (λ acc T => acc.push_ty T) init
        (Γ.zipIdx).foldlM (λ acc (t, i) => process_ty G wf Δ Γ acc #i t) eG


def synth_coercion_term (G : GlobalEnv) (Δ : KindEnv) (Γ : TyEnv) (eG : Core.Ppcc.EqGraph G Δ Γ) : Ty -> Option Term
| (T1 ~[K]~ T2) => do
  let K'  <- T1.infer_kind G Δ
  let K'' <- T2.infer_kind G Δ
  if K' == K'' && K' == K
  then
    if T1 == T2 then return (refl! T1)
    else
    do
        match h : G.wf_globals with
        | some () =>
          let wf := wf_global_sound h
          let ⟨t, _⟩ <- eG.ask G wf Δ Γ K T1 T2
          return t
        | _ => none
  else none
| _ => none

theorem synth_coercion_term_sound :
  synth_coercion_term G Δ Γ eG T = some c ->
  G&Δ, Γ ⊢ c : T
 := by
 intro j;
 unfold synth_coercion_term at j
 split at j
 · simp at j;
   rw[Option.bind_eq_some_iff] at j; rcases j with ⟨K', j1, j⟩
   rw[Option.bind_eq_some_iff] at j; rcases j with ⟨K'', j2, j⟩
   simp at j;
   rcases j with ⟨⟨e1, e2⟩, j⟩
   subst e1; subst e2
   split at j
   · case _ e =>
     simp at e; subst e; simp at j; subst c;
     have lem := infer_kind_sound j1; constructor; apply lem
   · split at j <;> try simp at j
     rw[Option.bind_eq_some_iff] at j; rcases j with ⟨⟨t, tj⟩, j4, j⟩
     simp at j; subst j; apply tj
 · cases j


def fundep_candidates {G : Core.GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : Ppcc.EqGraph G Δ Γ) :
  Option (List ((t : Term) ×' (τ : Ty) ×' G&Δ, Γ ⊢ t : τ))
:= G.foldlM (init := []) (λ acc x => match x with
    | .openm x ⟨_, Ks1, 0, #(), 2, #(T1, T2), τ1 ~[K]~ τ2⟩ => do
      let (C, _) <- T1.spine
      let (C2, _) <- T2.spine
      if C == C2 then

      -- get global instances
      let insts : List (Term × Ty) := G.filterMap (λ x => match x with
        | .octor x ⟨naI, Ks1I, nbI, Ks2I, ncI, TsI, RI⟩ => do
          let (CI, _) <- RI.spine
          if CI == C
          then

            let σsE := (TsI.map (λ τ => match τ with
                        | Core.Ty.eq K τ τ' => (Core.Ty.unify τ' τ)-- .map (λ x : Finset Nat × Subst Core.Ty => x.2)
                        -- TODO: Need to do some existential escape check?
                        | _ => return (Subst.id Core.Ty))).sequence
            let σsE' : Vec (Subst Core.Ty) ncI <- σsE
            let σsE'' : Subst Core.Ty := σsE'.foldr (init := Subst.id Core.Ty) (λ σ acc => Subst.compose acc σ)

            let τsE := (List.range nbI).reverse.map (λ x => (t#x)[σsE''])
            let ⟨_, τsE⟩ := Lilac.Vec.from_list τsE

            let τsU := (List.range naI).reverse.map (λ x => (t#x)[σsE''])
            let ⟨_, τsU⟩ := Lilac.Vec.from_list (τsU⟨Ren.add Core.Ty nbI⟩)

            let TsI' := TsI.map (λ (x : Core.Ty) => x[σsE''])
            let TsI' := TsI'.map (Core.Synth.synth_coercion_term G Δ Γ eG)
            let TsI' <- TsI'.sequence

            let t := inst! x τsU τsE TsI'.to

            return (t, RI[σsE''])

          else none
        | _ => none)

      -- check if any thing in Γ can be used to instantiate T1 T2
      --
      -- Step 1.
      -- Obtain pairwise things in Γ such that they belong to the same class as T1 T2
        let candidates : List ((Term × Ty) × (Term × Ty)) /-×' G&Δ,Γ ⊢ t : τ-/
            := let locals := Γ.zipIdx.map (λ (τ, x) => (#x, τ))
               (locals ++ insts).mkPairs


        let candidates : List (((t : Term) ×' (τ : Ty) ×' G&Δ, Γ ⊢ t : τ))
          := candidates.filterMap (λ p : (Term × Ty) × Term × Ty =>
          match p.1.2.spine, p.2.2.spine with
          | .some (C1, _), .some (C2, _) =>
            if C1 == C2 && C1 == C
            then do
              let ⟨T1r, _, c1, _⟩ <- eG.get_rep_view_or_same wf p.1.2
              let ⟨T2r, _, c2, _⟩ <- eG.get_rep_view_or_same wf p.2.2
              let ⟨supp1, σ1⟩ <- Ty.ty_match T1 T1r
              let ⟨supp2, σ2⟩ <- Ty.ty_match T2 T2r
              let σ <- Subst.paste supp1 supp2 σ1 σ2
              let τ1' := τ1[σ]
              let τ2' := τ2[σ]

       -- Step 2
       --
       -- For each candiate
       -- check if the fundep can be applied to obtain a non-trivial equality
       -- meaning τ1 and τ2 are genuinely different
              let c := eG.ask G wf Δ Γ K τ1' τ2'
              if c.isSome
              then none
              else
                let τs := (List.range Ks1.length).reverse.map (λ x => (t#x)[σ])
                let ⟨_, τs⟩ := Vec.from_list τs
                let t1 := Term.cast t#0 c1 p.1.1
                let t2 := Term.cast t#0 c2 p.2.1
                let t := openm! x τs #() #(t1, t2).to
                match h : t.infer_type G Δ Γ with -- Cheating?
                | none => none
                | some τ_inf =>
                  if e : τ_inf == τ1' ~[K]~ τ2' then
                  have
                    lem := infer_type_sound wf h
         -- Step 3.
         -- Return the witness term along with the equality that it witnesses
                    return ⟨t, τ1' ~[K]~ τ2', by simp at e; subst e; apply lem⟩
                  else none
            else none
          | _, _ => none)


        return acc ++ candidates
      else acc
    | _ => acc )


-- Check if there is an equality that can be discovered by using fundep function in G
-- and some evidences in Γ
-- Ideally I want this to be an EqGraph -> EqGraph function as there should be no failure
partial def improvement {G : Core.GlobalEnv} {Δ : KindEnv} {Γ : TyEnv} (wf : ⊢ G) (eG : Core.Ppcc.EqGraph G Δ Γ) :
   Option (Core.Ppcc.EqGraph G Δ Γ) := do
   let fds <- fundep_candidates wf eG
   if fds.isEmpty
   then return eG
   else
   -- we ought to saturate improvement
   let eG' <- fds.foldlM (init := eG) (λ acc ⟨t, τ, j⟩ => Core.Synth.EqGraph.process_ty_no_infer G wf Δ Γ acc t τ j)
   improvement wf eG'


def build_eq_graph (G : GlobalEnv) (Δ : KindEnv) (Γ : TyEnv) :
  Option (Ppcc.EqGraph G Δ Γ)
:= do
   match h : G.wf_globals with
   | some () =>
     let wf := wf_global_sound h
     let init : Ppcc.EqGraph G Δ Γ := Ppcc.EqGraph.empty
     let init <- G.foldlM (λ acc g => match g with
       | .data _ s _ _ => acc.push_ty gt#s
       | _ => acc) init
     let eG <- Γ.foldlM (λ acc T => acc.push_ty T) init
     (Γ.zipIdx).foldlM (init := eG) (λ acc (t, i) => do
         let eG <- EqGraph.process_ty G wf Δ Γ acc #i t
         improvement wf eG)
   | none => none


namespace EqGraph.Test

theorem CtxWf : ⊢ [] := by constructor

def mEG1 : Option (Core.Ppcc.EqGraph [] [★, ★, ★, ★] [t#0 ~[★]~ t#1, t#1 ~[★]~ t#2])
  := EqGraph.process_tyenv (G := []) (Δ := [★, ★, ★, ★]) (wf := CtxWf) (Γ := [t#0 ~[★]~ t#1, t#1 ~[★]~ t#2])

def test1 : Option Ty := do
  let eG <- mEG1
  let Δ := [★, ★, ★, ★]
  let Γ := [t#0 ~[★]~ t#1, t#1 ~[★]~ t#2]
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ  ★ t#0 t#2
  Term.infer_type [] Δ Γ t
-- #eval! mEG1
#guard test1 == some (t#0 ~[★]~ t#2)

def mEG2 : Option (Core.Ppcc.EqGraph [] [★ -:> ★, ★ -:> ★, ★, ★] [(t#0 • t#2) ~[★]~ (t#1 • t#3)])
  := EqGraph.process_tyenv [] CtxWf [★ -:> ★, ★ -:> ★, ★, ★] [(t#0 • t#2) ~[★]~ (t#1 • t#3)]

-- #eval! repr mEG2

def test2 : Option Ty := do
  let eG <- mEG2
  let Δ := [★ -:> ★, ★ -:> ★, ★, ★]
  let Γ := [(t#0 • t#2) ~[★]~ (t#1 • t#3)]
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ (★ -:> ★) t#1 t#0
  Term.infer_type [] Δ Γ t

#guard test2 == some (t#1 ~[★ -:> ★]~ t#0)

def test3 : Option Ty := do
  let eG <- mEG2
  let Δ := [★ -:> ★, ★ -:> ★, ★, ★]
  let Γ := [(t#0 • t#2) ~[★]~ (t#1 • t#3)]
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ ★ (t#2) (t#3)
  Term.infer_type [] Δ Γ t

#guard test3 == some (t#2 ~[★]~ t#3)

def mEG3 : Option (Core.Ppcc.EqGraph [] [★ -:> ★, ★ -:> ★, ★, ★, ★] [t#4 ~[★]~ (t#0 • t#2), t#4 ~[★]~ (t#1 • t#3)])
  := EqGraph.process_tyenv [] CtxWf [★ -:> ★, ★ -:> ★, ★, ★, ★] [t#4 ~[★]~ (t#0 • t#2), t#4 ~[★]~ (t#1 • t#3)]

def test4 : Option Ty := do
  let eG <- mEG3
  let Δ := [★ -:> ★, ★ -:> ★, ★, ★, ★]
  let Γ := [t#4 ~[★]~ (t#0 • t#2), t#4 ~[★]~ (t#1 • t#3)]
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ ★ (t#2) (t#3)
  Term.infer_type [] Δ Γ t

-- #eval! mEG3
-- #eval! mEG3.map (Ppcc.EqGraph.get_eq_class CtxWf · t#4)
#guard test4 == some (t#2 ~[★]~ t#3)


def mEG4 : Option (Core.Ppcc.EqGraph [] [★ -:> ★, ★ -:> ★, ★, ★, ★] [t#4 ~[★]~ (t#0 • t#2), (t#0 • t#2) ~[★]~ (t#1 • t#3)])
  := EqGraph.process_tyenv [] CtxWf [★ -:> ★, ★ -:> ★, ★, ★, ★] [t#4 ~[★]~ (t#0 • t#2), (t#0 • t#2) ~[★]~ (t#1 • t#3)]

def test5 : Option Ty := do
  let eG <- mEG4
  let Δ := [★ -:> ★, ★ -:> ★, ★, ★, ★]
  let Γ := [t#4 ~[★]~ (t#0 • t#2), (t#0 • t#2) ~[★]~ (t#1 • t#3)]
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ ★ (t#4) (t#1 • t#3)
  Term.infer_type [] Δ Γ t

-- #eval! mEG4
#guard test5 == some (t#4 ~[★]~ (t#1 • t#3))

def mEG5 : Option (Core.Ppcc.EqGraph [] [★ -:> ★, ★ -:> ★, ★, ★, ★, ★, ★] [t#4 ~[★]~ (t#0 • t#2), t#5 ~[★]~ (t#1 • t#3), t#4 ~[★]~ t#6, t#5 ~[★]~ t#6])
  := EqGraph.process_tyenv [] CtxWf [★ -:> ★, ★ -:> ★, ★, ★, ★, ★, ★] [t#4 ~[★]~ (t#0 • t#2), t#5 ~[★]~ (t#1 • t#3), t#4 ~[★]~ t#6, t#5 ~[★]~ t#6]

-- #eval! mEG5

def test6 : Option Ty := do
  let eG <- mEG5
  let Δ := [★ -:> ★, ★ -:> ★, ★, ★, ★, ★, ★]
  let Γ := [t#4 ~[★]~ (t#0 • t#2), t#5 ~[★]~ (t#1 • t#3), t#4 ~[★]~ t#6, t#5 ~[★]~ t#6]
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ ★ (t#1 • t#2) (t#1 • t#3)
  Term.infer_type [] Δ Γ t

#guard test6 == some ((t#1 • t#2) ~[★]~ ((t#1 • t#3)))

def test7 : Option Ty := do
  let eG <- mEG5
  let Δ := [★ -:> ★, ★ -:> ★, ★, ★, ★, ★, ★]
  let Γ := [t#4 ~[★]~ (t#0 • t#2), t#5 ~[★]~ (t#1 • t#3), t#4 ~[★]~ t#6, t#5 ~[★]~ t#6]
  -- let ⟨t1, _, _, _ ⟩ <- eG.get_rep_view CtxWf t#4
  -- let ⟨t2, _, _, _ ⟩ <- eG.get_rep_view CtxWf (t#1 • t#2)
  -- return (t1, t2)
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ ★ (t#4) (t#1 • t#2)
  Term.infer_type [] Δ Γ t

#guard test7 == some ((t#4) ~[★]~ ((t#1 • t#2)))

def mEG6 :=  EqGraph.process_tyenv [] CtxWf [★, ★, ★] [t#0 ~[★]~ t#1, t#2 ~[★]~ t#2]

-- #eval! mEG6

def test8 := do
  let Δ := [★, ★, ★]
  let Γ := [t#0 ~[★]~ t#1, t#2 ~[★]~ t#2]
  let eG <- mEG6
  -- let ⟨t1, _⟩ <- eG.get_rep_view CtxWf (t#1 -:> t#2)
  -- let ⟨t2, _ ⟩ <- eG.get_rep_view CtxWf (t#0 -:> t#2)
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ  Γ ★ (t#0 -:> t#2) (t#1 -:> t#2)
  -- return (t1, t2, t)
  -- return eG
  Term.infer_type [] Δ Γ t

#guard test8 == some (t#0 -:> t#2 ~[★]~ (t#1 -:> t#2))

def mEG7 :=  EqGraph.process_tyenv [] CtxWf [★, ★, ★ -:> ★] [t#0 ~[★]~ (t#2 • t#1)]

def test9 := do
  let Δ := [★, ★, ★ -:> ★]
  let Γ := [t#0 ~[★]~ (t#2 •t#1)]
  let eG <- mEG7
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ  Γ ★ (t#0 -:> t#1) ((t#2 • t#1) -:> t#1)
  Term.infer_type [] Δ Γ t

#guard test9 == some ((t#0 -:> t#1) ~[★]~ ((t#2 • t#1) -:> t#1))


def mEG8 :=  EqGraph.process_tyenv [] CtxWf [★, ★ -:> ★, ★ -:> ★] [t#1 ~[★ -:> ★]~ t#2]
def test10 := do
  let Δ := [★, ★ -:> ★, ★ -:> ★]
  let Γ := [t#1 ~[★ -:> ★]~ t#2]
  let eG <- mEG8
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ  Γ ★ (t#1 • t#0) (t#2 • t#0)
  Term.infer_type [] Δ Γ t

#guard test10 == some ((t#1 • t#0) ~[★]~ (t#2 • t#0))


def mEG11 :=  EqGraph.process_tyenv [] CtxWf [★, ★, ★, ★, ★, ★, ★, ★ -:> ★]
              [t#4 ~[★]~ (t#7 • t#0), t#5 ~[★]~ (t#7 • t#1), t#0 ~[★]~ t#1]

def test11 := do
  let Δ := [★, ★, ★, ★, ★, ★, ★, ★ -:> ★]
  let Γ := [t#4 ~[★]~ (t#7 • t#0), t#5 ~[★]~ (t#7 • t#1), t#0 ~[★]~ t#1]
  let eG <- mEG11
  -- return eG
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ  Γ ★ t#4 t#5
  Term.infer_type [] Δ Γ t

#guard test11 == some (t#4 ~[★]~ t#5)

def test12 := do
  let Δ := [★, ★, ★, ★, ★, ★, ★ -:> ★, ★ -:> ★]
  let Γ := [t#4 ~[★]~ (t#7 • t#0), t#5 ~[★]~ (t#6 • t#1), t#0 ~[★]~ t#1, t#6 ~[★ -:> ★]~ t#7]
  let mEG12 :=  EqGraph.process_tyenv [] CtxWf Δ Γ
  let eG <- mEG12
  let ⟨t, _⟩ <- eG.ask [] CtxWf Δ  Γ ★ t#4 t#5
  Term.infer_type [] Δ Γ t

#guard test12 == some (t#4 ~[★]~ t#5)

def test13 := do
  let Δ := [★, ★, ★, ★, ★]
  let Γ := [t#4 ~[★]~ (t#0 -:> t#2), t#4 ~[★]~ (t#1 -:> t#3)]
  let meG := EqGraph.process_tyenv [] CtxWf Δ Γ
  let eG <- meG

  return repr eG
  -- let ⟨t, _⟩ <- eG.ask [] CtxWf Δ Γ ★ (t#2) (t#3)
  -- Term.infer_type [] Δ Γ t


#eval test13

end EqGraph.Test

end Core.Synth
