import Core.Metatheory.Erasure.Definition
import Core.Reduction
import Core.Untyped.Definition
import Core.Metatheory.Erasure.Lemmas.Subst

open Lilac
open LeanSubst

namespace Core

theorem Vec.erase_map_to {t3 : Fun.Vec Term m} : 
  (Fun.Vec.to fun i => (t3 i).erase) = Vec.map Term.erase (↑t3) := by
  induction ↑t3 using Fun.Vec.induction <;> try simp
  case nil => 
    simp[Fun.Vec.nil]
    trivial
  case cons t hd tl => 
    rw[←tl]
    simp[Fun.Vec.to, Fun.Vec.induction]
    apply And.intro <;> try simp
    case _ =>
      simp[Fun.Vec.uncons, Fun.Vec.head]
      have h1 : Fun.Vec.cons t hd 0 = t := by
        simp[Fun.Vec.cons, Fin.cases]
      rw[h1]
    case _ => congr 2

theorem erasure_data_prop {vm : Fun.Vec Term m} {ctors : Vec Constructor m}:
  Term.IsData v vm ctors 
  → Untyped.Term.IsData (Fun.Vec.to (fun i => ‖vm i‖)) (ctors.map Constructor.erase) := by
  intros h
  cases h
  case _ => exact .nil 
  case _ m1 m2 n1 n2 x c ct t1 t2 t3 ts hd htl =>
    have hd' := erasure_data_prop htl
    have hs' : .spctor c (Term.erase <$> t3) = ‖vm.head‖ := by rw[←hd]; simp
    have hc' : ⟨c, n1, Fun.Vec.to fun i => ‖t3 i‖ ⟩ = ‖ct‖  := by
      rw[←ts]
      simp[Erasure.erase]
      rw[Vec.erase_map_to]
    exact .cons hd' hs' hc'

theorem Pattern.match_inj :
  Pattern.Match (c::cs) (p::ps)
  → Pattern.Match cs ps ∧ c.fst = p.fst
    := by 
    intros h
    cases cs <;> cases ps <;> apply And.intro <;> cases h <;> try grind only

theorem erasure_pattern_match {ctors : Vec Constructor m} {pm : Pattern m} :
  Pattern.Match ctors pm
  → Untyped.Pattern.Match (ctors.map Constructor.erase) ‖pm‖ := by 
    intros h
    cases ctors
    cases pm <;> try simp
    case _ => exact .nil
    case _ n hd tl => 
      unfold Vec.map
      cases hp : pm
      case _ ph ptl =>
        rw[hp] at h
        let ⟨htl, hcp⟩ := Pattern.match_inj h
        generalize hp' : ‖ph :: ptl‖ = pm'
        simp[Pattern.erase] at hp'
        cases hp'
        cases hd
        let htl' := erasure_pattern_match htl
        rw[←hcp] 
        exact .cons htl' rfl rfl

@[simp]
theorem Subst.erase_append {l : List (Action Term)} {σ : Subst Term} :
  ‖l ++ σ‖  = ‖l‖ ++ ‖σ‖ := by 
  induction l
  trivial
  case _ _ tail ih =>
    simp[Subst.cons]
    funext n
    simp_all
    split <;> split
    -- TODO: maybe combine re + su cases somehow?
    case _ _ heq =>
      cases heq
      simp
    case _ k _ _ heq =>
      have hs : re k = ‖(re k : Action Term)‖ := by rfl 
      rw[hs, ←heq]
      simp
      simp[←ih]
    case _ _ heq => 
      cases heq
      simp
    case _ k _ _ heq =>
      have hs : su k.erase = ‖su k‖ := by rfl 
      rw[hs, ←heq]
      simp
      simp[←ih]

-- theorem erasure_ctr_subst {ctors : Vec Constructor m} {σ : Subst Term} :
--     ‖Constructor.subst ctors ++ σ‖ =
--     Untyped.Constructor.subst ‖ctors‖ ++ ‖σ‖ := by
--   induction ctors
--   · simp[Constructor.subst]
--     trivial
--   case _ n ct ctl ih =>
--     unfold Constructor.subst
--     unfold Untyped.Constructor.subst
--     split
--     grind only
--     case _ k _ _ _ _ _ q ts _ _ heq =>
--       split
--       grind only
--       case _ k' _ q' ts' _ _ heq' => 
--         have hk : n = k := by grind only
--         have hk' : n = k' := by grind only
--         subst hk
--         subst hk'
--         injection eq_of_heq heq with _ hd htl
--         injection eq_of_heq heq' with _ hd' htl'
--         have hq : q = q' := by 
--           rw[hd] at hd'
--           simp[Erasure.erase] at hd'
--           grind only
--         subst hq
--         have hts : ts' = ‖ts‖  := by 
--           rw[hd] at hd'
--           simp[Erasure.erase] at hd'
--           simp[Erasure.erase]
--           grind only
--         rw[←htl, ←htl', hts]
--

--  TODO: use theorems in Subst for this.
theorem erasure_data_subst {bs : Fun.Vec Term n} : 
  t2 = (bs i)[Constructor.subst_type ctors ++ LeanSubst.Subst.id Ty][Constructor.subst ctors ++ LeanSubst.Subst.id Term]
  → ‖t2‖  = ‖bs i‖[Untyped.Constructor.subst ‖ctors‖ ++ Subst.id Untyped.Term] := by
  intro h
  rw[h]
  generalize hts : Constructor.subst ctors ++ Subst.id Term = ts
  generalize htys : Constructor.subst_type ctors ++ Subst.id Ty = tys
  let lem1 := erasure_smap ts ((bs i)[tys])
  let lem2 := erasure_subst_ty tys (bs i)
  rw[lem1, lem2]
  subst ts
  congr 1 
  rw[←Constructor.erase_subst]
  apply Subst.erase_append

theorem erasure_openm_subst {Ts1 : Vec Ty m1} {Ts2 : Vec Ty m2} {b' b : Term} :
  b' = b[Constructor.subst_type ctors ++ Ts2.list.reverse.map su ++ Ts1.list.reverse.map su ++ Subst.id Ty][Constructor.subst ctors ++ Subst.id Term] →
  ‖b'‖ = ‖b‖[Untyped.Constructor.subst ‖ctors‖ ++ Subst.id Untyped.Term] := by
  intros h
  rw[h]
  generalize hts : Constructor.subst ctors ++ Subst.id Term = ts
  generalize htys : Constructor.subst_type ctors ++ Ts2.list.reverse.map su ++ Ts1.list.reverse.map su ++ Subst.id Ty = tys
  let lem1 := erasure_smap ts b[tys]
  let lem2 := erasure_subst_ty tys b
  rw[lem1, lem2]
  congr 1
  rw[←Constructor.erase_subst]
  subst ts
  apply Subst.erase_append 
