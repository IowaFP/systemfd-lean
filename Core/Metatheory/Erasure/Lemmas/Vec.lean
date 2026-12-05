import Core.Metatheory.Erasure.Definition

open LeanSubst
open Lilac

namespace Core

theorem erasure_cong {t1 t2 : Term} :
  t1 = t2 → ‖t1‖ = ‖t2‖  := by grind only

theorem erasure_match_cong {ss ss' : Lilac.Fun.Vec Term m}:
  (∀ (j : Fin m), j ≠ i → ss j = ss' j) →
  ∀ (j : Fin m), j ≠ i → ‖ss j‖  = ‖ss' j‖  := by 
  intros hin j hji
  induction i <;> try simp
  have hs := hin j hji
  apply erasure_cong hs
