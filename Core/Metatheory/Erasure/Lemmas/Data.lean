import Core.Metatheory.Erasure.Definition
import Core.Reduction
import Core.Untyped.Definition

open Lilac
open LeanSubst

namespace Core

#check Fun.Vec

theorem erasure_data_prop {vm : Vec Term m} {ctors : Vec Constructor m}:
  Term.IsData v vm ctors → Untyped.Term.IsData (vm.map Term.erase) (ctors.map Constructor.erase) := by
  intros h
  cases h
  case _ => exact .nil 
  case _ m1 m2 n x ts cs c t ct t1 t2 t3 hd hs hc =>
    have hd' := erasure_data_prop hd
    have hs' : .spctor c (Term.erase <$> t3) = ⟦t⟧ := by rw[←hs]; simp
    have hc' : ⟨c, n, Fun.Vec.to fun i => ⟦t3 i⟧⟩ = ⟦ct⟧ := by
      rw[←hc]; 
      simp;
      congr 2;
      have lem1 : (Fun.Vec.to fun i => ⟦t3 i⟧) = Vec.map Term.erase (↑t3) := by
        induction ↑t3 using Fun.Vec.induction <;> try simp
        case nil => 
          simp[Fun.Vec.nil]
          sorry 
        repeat sorry 
      apply lem1
    exact .cons hd' hs' hc'

theorem erasure_pattern_match {ctors : Vec Constructor m} {ps : Fun.Vec (Pattern m) n} {i : Fin n} :
  Pattern.Match ctors (ps i)
  → Untyped.Pattern.Match (ctors.map Constructor.erase) ⟦ps i⟧ := by 
    sorry

 -- theorem erasure_match_result 
