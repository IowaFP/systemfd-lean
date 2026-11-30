import Core.Metatheory.Erasure.Definition
import Core.Reduction
import Core.Untyped.Definition

open Lilac
open LeanSubst

namespace Core

def Fun.Vec.map {A : Type u} {B : Type b} {n : Nat} (g : A → B) (v : Fun.Vec A n) : Fun.Vec B n :=
  fun (i : Fin n) => g (v i)

theorem Fun.Vec.map_to {A : Type b} {B : Type b} {n : Nat} (g : A → B) (v : Fun.Vec A n) :
  (Fun.Vec.map g v).to = Lilac.Vec.map g v := by 
  sorry

theorem erasure_data_prop {vm : Vec Term m} {vcm : Vec Constructor m}:
  Term.IsData v vm vcm → Untyped.Term.IsData (vm.map Term.erase) (vcm.map Constructor.erase) := by
  intros h
  cases h
  case _ => exact .nil 
  case _ m1 m2 n x ts cs c t ct t1 t2 t3 hd hs hc =>
    have hd' := erasure_data_prop hd
    have hs' : .spctor c (Term.erase <$> t3) = ⟦t⟧ := by rw[←hs]; simp
    let t3' := Fun.Vec.map Term.erase ↑t3
    have hc' : ⟨c, n, t3'⟩ = ⟦ct⟧ := by 
      rw[←hc]; 
      simp;
      subst t3'
      congr 2
      rw[Fun.Vec.map_to Term.erase t3]
    exact .cons hd' hs' hc'

theorem erasure_pattern_match {ctors : Vec Constructor m} {ps : Fun.Vec (Pattern m) n} {i : Fin n} :
  Pattern.Match ctors (ps i)
  → Untyped.Pattern.Match (ctors.map Constructor.erase) ⟦ps i⟧ := by 
    sorry

 -- theorem erasure_match_result 
