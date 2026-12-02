import Core.Metatheory.Erasure.Definition
import Core.Reduction
import Core.Untyped.Definition

open Lilac
open LeanSubst

namespace Core

theorem Vec.erase_map_to {t3 : Fun.Vec Term m} : 
  (Fun.Vec.to fun i => ⟦t3 i⟧) = Vec.map Term.erase (↑t3) := by
  induction ↑t3 using Fun.Vec.induction <;> try simp
  case nil => 
    simp[Fun.Vec.nil]
    conv =>
      pattern (fun x => _)
      ext x
      tactic => 
        change Term.erase (nomatch x) = Fin.elim0 x
        exact Fin.elim0 x
    rfl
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

theorem erasure_data_prop {vm : Vec Term m} {ctors : Vec Constructor m}:
  Term.IsData v vm ctors → Untyped.Term.IsData (vm.map Term.erase) (ctors.map Constructor.erase) := by
  intros h
  cases h
  case _ => exact .nil 
  case _ m1 m2 n x ts cs c t ct t1 t2 t3 hd hs hc =>
    have hd' := erasure_data_prop hd
    have hs' : .spctor c (Term.erase <$> t3) = ⟦t⟧ := by rw[←hs]; simp
    have hc' : ⟨c, n, Fun.Vec.to fun i => ⟦t3 i⟧⟩ = ⟦ct⟧ := by
      rw[←hc]
      simp
      rw[Vec.erase_map_to]
    exact .cons hd' hs' hc'

theorem erasure_pattern_match {ctors : Vec Constructor m} {ps : Fun.Vec (Pattern m) n} {i : Fin n} :
  Pattern.Match ctors (ps i)
  → Untyped.Pattern.Match (ctors.map Constructor.erase) ⟦ps i⟧ := by 
    intros h
    cases ctors
    cases ps i <;> try simp
    case _ => 
      exact .nil
    case _ n hd tl => 
      unfold Vec.map
      cases hp : ps i
      case _ hd' tl' =>
        rw[hp] at h
        -- exact .cons sorry sorry sorry
        repeat sorry

 -- theorem erasure_match_result 
