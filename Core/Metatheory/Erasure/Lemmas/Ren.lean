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
  ‖n :: r‖ = n :: ‖r‖ := by simp[Ren.erase, Ren.cons]

theorem Term.erasure_ren_cons {r : Ren Term} : {ℓ : List Nat}  →
  ‖ℓ ++ r‖ = ℓ ++ ‖r‖
| .nil => by simp
| .cons h tl => by
  generalize hs : tl ++ ‖r‖ = s
  let lem1 := Term.erasure_ren_cons (ℓ := tl) (r := r) 
  let lem2 := Term.erasure_ren_append (n := h) (r := tl ++ r) 
  simp at lem1
  simp at lem2
  simp[Ren.append_cons, ←lem1, lem2]

theorem Term.erasure_ren_compose {r1 r2 : Ren Term}:
  ‖r1 ∘ r2‖  = ‖r1‖ ∘ ‖r2‖ := by simp[Ren.erase, Ren.compose]

theorem Pattern.erasure_bind {p : Fun.Vec (Pattern m) n} :
  (‖p‖ i).bind  = (p i).bind := by
  induction p using Fun.Vec.induction with
    | nil => apply Fin.elim0 i
    | cons hd ih =>
      unfold Pattern.bind
      unfold Untyped.Pattern.bind
      split
      · split <;> trivial
      case _ m1 _ _ _ _ _ _ _ htl =>
        split
        trivial
        case _ m2 _ _ _ _ _ _ _ _ _ heq =>
          sorry
      repeat sorry
  -- induction p i <;> cases ‖p‖ i
  -- simp[Pattern.bind, Untyped.Pattern.bind]
  -- case _ ih _ _ => 
    
  -- unfold Erasure.erase
  -- unfold instErasureVec_1
  -- unfold Pattern.bind
  -- induction n
  -- apply Fin.elim0 i
  -- case _ ih =>
  --   sorry

theorem Term.erasure_ren_lift {r : Ren Term} {p : Fun.Vec (Pattern m)
n} (i : Fin n) :
  ‖r.lift (p i).bind‖  = ‖r‖.lift (‖p‖ i).bind:= by
  simp
  let lem1 := Term.erasure_ren_cons (ℓ := 0..(p i).bind) (r := r ∘ Ren.add Term (p i).bind)
  let lem2 := Term.erasure_ren_compose (r1 := r) (r2 := Ren.add Term (p i).bind)
  simp at lem1
  simp at lem2
  simp[lem1, lem2, Pattern.erasure_bind]
  congr 2

@[simp]
theorem Term.erasure_rmap {r : Ren Term} : {t : Term} →
  ‖t⟨r⟩‖ = ‖t‖.rmap (Ren.erase r)
| #x => by rfl
| d#x => by rfl
| .spctor .. => by
    simp
    funext n
    apply Term.erasure_rmap
| .ctor0 .. => by rfl
| .ctor1 (.prj _) t => Term.erasure_rmap (t := t)
| .ctor1 (.appt  _) t => by
  simp
  apply Term.erasure_rmap (t := t)
| .ctor2 .app t1 t2 => by
  simp
  apply And.intro
  repeat apply Term.erasure_rmap
| .ctor2 .apptc _ _ => by simp
| .lam _ t => by
  let lem1 := erasure_rmap (t := t) (r := r.lift)
  simp at lem1
  simp[lem1]
  rfl
| .tbind .allc _ _ => by simp
| .tbind .lamt _ t => by
  simp
  apply Term.erasure_rmap
| .cast _ _ t => Term.erasure_rmap (t := t)
| .mtch  m n vm pmn vn => by
  simp
  funext
  apply And.intro
  funext
  apply Term.erasure_rmap
  funext k
  generalize hr1 :
    0..(pmn k).bind ++ r ∘ Ren.add Term (pmn k).bind = r1
  let lem1 := erasure_rmap (t := vn k) (r := r1)
  simp at lem1
  simp[lem1]
  congr 1
  subst r1
  let lem2 := Term.erasure_ren_lift (r := r) (p := pmn) k
  simp[Erasure.erase] at lem2
  apply lem2

theorem Pattern.erasure_ren_ty 
  {p : Fun.Vec (Pattern m) n} {k : Fin n} {r : Ren Ty}:
  ‖(p k)⟨r⟩‖ = ‖p k‖ := by
  induction p k
  simp
  case _ ih =>
    simp
    sorry

theorem erasure_ren_ty {r : Ren Ty} : {t : Term} →
  t⟨r⟩.erase = t.erase
| #x | d#x | .ctor0 _ => rfl
| .ctor1 (.prj _) _ | .ctor1 (.appt _ ) _ => by
  simp
  apply erasure_ren_ty
| .ctor2 .app .. => by
  simp
  apply And.intro <;> apply erasure_ren_ty
| .ctor2 .apptc .. => by simp
| .spctor .. => by
  simp
  funext <;> apply erasure_ren_ty
| .tbind .allc .. => by simp
| .tbind .lamt .. | .lam x t | .cast .. => by
  simp
  apply erasure_ren_ty
| .mtch m n vm pnm vn => by
  simp
  apply And.intro
  funext <;> apply erasure_ren_ty
  apply And.intro
  · funext k
    apply Pattern.erasure_ren_ty (p := pnm) (k := k) (r := r)
  · funext k
    apply erasure_ren_ty

theorem erasure_hcompose_ren (r : Ren Ty) (σ : Subst Term) : {t : Term} →
  ‖t[σ ◾ r]‖ = ‖t[σ]‖
| #x => by 
  simp
  have lem1 := erasure_ren_ty (t := σ.act x) (r := r)
  simp at lem1
  simp[lem1]
| d#x | .ctor0 .. => by simp
| .ctor1 v _ => by
  simp
  cases v <;> simp <;> apply erasure_hcompose_ren
| .ctor2 .app t1 t2 => by
  simp
  apply And.intro
  iterate 2 apply erasure_hcompose_ren
| .spctor .. => by
  simp
  funext n
  apply erasure_hcompose_ren
| .ctor2 .apptc t1 t2 => by simp
| .lam _ t => by 
  simp
  let lem1 := erasure_hcompose_ren (t := t) (σ := σ.lift)
  simp at lem1
  apply lem1
| .tbind .lamt _ t => by
  simp
  let lem1 := erasure_hcompose_ren (r ∘ Ren.succ Ty) σ (t := t)
  let lem2 := erasure_hcompose_ren (Ren.succ Ty) σ (t := t)
  simp at lem1
  simp at lem2
  simp[lem1, lem2]
| .tbind .allc _ _ => by simp
| .cast .. => by simp; apply erasure_hcompose_ren
| .mtch n m vm pmn vn => by
  simp 
  apply And.intro
  · funext
    apply erasure_hcompose_ren
  · funext k
    sorry
