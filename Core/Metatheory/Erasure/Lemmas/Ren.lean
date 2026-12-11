import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped
import Core.Metatheory.Erasure.Definition

open Lilac
open LeanSubst

namespace Core

@[simp]
theorem Term.erasure_ren_append {r : Ren Term}:
  ‖n :: r‖ = n :: ‖r‖ := by
  dsimp[Erasure.erase, Ren.erase]
  congr

theorem Term.erasure_ren_cons {r : Ren Term} : {ℓ : List Nat}  →
  ‖ℓ ++ r‖ = ℓ ++ ‖r‖
| .nil => by simp
| .cons h tl => by
  generalize hs : tl ++ ‖r‖ = s
  let lem1 := Term.erasure_ren_cons (ℓ := tl) (r := r) 
  simp[Ren.append_cons, ←lem1]

theorem Term.erasure_ren_compose {r1 r2 : Ren Term}:
  ‖r1 ∘ r2‖  = ‖r1‖ ∘ ‖r2‖ := by 
  dsimp[Erasure.erase, Ren.erase]
  simp[Ren.compose]

@[simp]
theorem Pattern.erase_index {p : Fun.Vec (Pattern m) n}:
  ‖p i‖ = ‖p‖ i := by dsimp[Erasure.erase, Ren.erase]

@[simp]
theorem Pattern.erasure_bind {p : Pattern m} :
  ‖p‖.bind  = p.bind := by
    dsimp[Erasure.erase, Pattern.erase]
    induction p
    simp[Pattern.bind, Untyped.Pattern.bind]
    simp[bind, Untyped.Pattern.bind]
    congr

theorem Pattern.erasure_ren_lift (r : Ren Term) (p : Fun.Vec (Pattern m)
n) (i : Fin n) :
  ‖r.lift (p i).bind‖  = ‖r‖.lift (‖p‖ i).bind:= by
  have lem0 := Pattern.erasure_bind (p := p i)
  simp at lem0
  simp[lem0]
  apply Term.erasure_ren_cons

@[simp]
theorem Term.erasure_rmap {r : Ren Term} : {t : Term} →
  ‖t⟨r⟩‖ = ‖t‖⟨‖r‖⟩
| #x => by rfl
| d#x => by rfl
| .spctor .. => by
    simp[Erasure.erase, Term.erase]
    congr
    funext n
    apply Term.erasure_rmap
| .ctor0 .. => by rfl
| .ctor1 (.prj _) t => Term.erasure_rmap (t := t)
| .ctor1 (.appt  _) t => by
  simp[Term.erase]
  congr
  apply Term.erasure_rmap (t := t)
| .ctor2 .app t1 t2 => by
  simp[Term.erase]
  congr <;> apply Term.erasure_rmap
| .ctor2 .apptc _ _ => by 
  simp[Term.erase, LeanSubst.rmap]
| .lam _ t => by
  simp[Term.erase]
  let lem1 := erasure_rmap (t := t) (r := r.lift)
  simp at lem1
  simp[lem1]
  congr
  simp
  congr
| .tbind .allc _ _ => by 
  simp[Term.erase, LeanSubst.rmap]
| .tbind .lamt _ t => by
  simp[Term.erase]
  congr
  apply Term.erasure_rmap
| .cast _ _ t => Term.erasure_rmap (t := t)
| .mtch  m n vm pmn vn => by
  simp[Term.erase]
  congr
  funext
  apply Term.erasure_rmap
  funext k
  generalize hr1 : (_ : List Nat) ++ (_ : Ren Term) = r1
  let lem1 := erasure_rmap (t := vn k) (r := r1)
  simp at lem1
  simp[lem1]
  congr 1
  subst r1
  let lem2 := Pattern.erasure_ren_lift (r := r) (p := pmn) k
  simp[Erasure.erase] at lem2
  apply lem2

theorem Pattern.erasure_ren_ty 
  {r : Ren Ty} : {p : Pattern m} →
  ‖p⟨r⟩‖ = ‖p‖ 
| .nil => rfl
| .cons .. => by
  simp[Erasure.erase, LeanSubst.rmap, Pattern.erase]
  apply Pattern.erasure_ren_ty

theorem erasure_ren_ty {r : Ren Ty} : {t : Term} →
  ‖t⟨r⟩‖ = ‖t‖
| #x | d#x | .ctor0 _ => rfl
| .ctor1 (.prj _) _ | .ctor1 (.appt _ ) _ => by
  simp[Term.erase]
  apply erasure_ren_ty
| .ctor2 .app .. => by
  simp[Term.erase]
  apply And.intro <;> apply erasure_ren_ty
| .ctor2 .apptc .. => by simp[Term.erase]
| .spctor .. => by
  simp[Term.erase]
  funext <;> apply erasure_ren_ty
| .tbind .allc .. => by simp[Term.erase]
| .tbind .lamt .. | .lam x t | .cast .. => by
  simp[Term.erase]
  apply erasure_ren_ty
| .mtch m n vm pmn vn => by
  simp[Term.erase]
  apply And.intro
  funext <;> apply erasure_ren_ty
  apply And.intro
  · funext k
    apply Pattern.erasure_ren_ty
  · funext k
    apply erasure_ren_ty

