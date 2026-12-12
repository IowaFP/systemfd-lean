import Core.Ty.Definition
import Core.Ty.Substitution
import Core.Ty.BEq

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Multiset.FinsetOps

open LeanSubst
open Lilac

namespace Subst

-- This is a special compose
-- It "pastes" two substitutions together such that
-- the overlapping elems have to be exactly the same
-- The ranges of the substitutions do not change.
-- This function needs to take in the "support" of both the
-- substitutions and make sure the above property holds for the compose
-- operation.
def paste (supp1 supp2 : Finset Nat) (σ1 σ2 : Subst Core.Ty) : Option (Subst Core.Ty) :=
  let i := supp1.val.inter supp2.val
  let b := i.toFinset.fold (· && ·) true (λ x => (t#x)[σ1] == (t#x)[σ2])
  if b
  then
    some ⟨λ x =>
            let t1 := (t#x)[σ1]
            let t2 := (t#x)[σ2]
            if t1 == t#x then su t2 else su t1 ⟩
  else
    none


end Subst

namespace Core.Ty

def ty_match_aux (supp : Finset Nat) : (τ1 τ2 : Core.Ty) -> Option (Finset Nat × Subst Core.Ty)
-- τ1 is the template, τ2 is the "ground" term
| t#v, τ =>
  return (insert v supp, ⟨λ x => if x == v then .su τ else .su t#x⟩)
| gt#x, gt#y => if x == y then return (supp, Subst.id Core.Ty) else none
| (A -:> B), (A' -:> B')
| (.app A B), (.app A' B') => do
  let ⟨supp1, σ1⟩ <- ty_match_aux supp A A'
  let ⟨supp2, σ2⟩ <- ty_match_aux supp B B'
  let σ <- Subst.paste supp1 supp2 σ1 σ2
  return ⟨supp1 ∪ supp2, σ⟩
| .eq K A B, .eq K' A' B' => do
  if K == K' then
  let ⟨supp1, σ1⟩ <- ty_match_aux supp A A'
  let ⟨supp2, σ2⟩ <- ty_match_aux supp B B'
  let σ <- Subst.paste supp1 supp2 σ1 σ2
  return ⟨supp1 ∪ supp2, σ⟩
  else none
| _, _ => none

def ty_match (τ1 τ2 : Core.Ty) : Option (Finset Nat × Subst Core.Ty) := Ty.ty_match_aux Finset.empty τ1 τ2

end Core.Ty
