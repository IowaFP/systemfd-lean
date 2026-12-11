import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped
import Core.Metatheory.Erasure.Definition
import Core.Metatheory.Erasure.Lemmas.Ren

open Lilac
open LeanSubst

namespace Core

theorem Pattern.erasure_subst (σ : Subst Ty) : (m : Nat) → (pmn : Pattern m) →
  ‖pmn.smap σ‖ = ‖pmn‖
| 0, .nil => by rfl
| n + 1, .cons _ _ => by
  simp[Erasure.erase, Pattern.erase]
  apply Pattern.erasure_subst

theorem erasure_subst_ty (σ : Subst Ty) : (b : Term) → ‖b[σ]‖ = ‖b‖
| #x | d#x | .ctor0 _ => by rfl
| .spctor v s v1 v2 ts => by
  simp [Term.erase]; funext;
  apply ((fun b' => erasure_subst_ty σ b') <$> ts)
| .ctor1 (.appt _) b => by simp[Term.erase]; apply erasure_subst_ty σ b
| .ctor1 (.prj n) b => by simp; apply erasure_subst_ty σ b
| .ctor2 .app t1 t2 => by
    simp[Term.erase]
    apply And.intro <;> try apply erasure_subst_ty
| .ctor2 .apptc _ _ => by rfl
| .cast _ _ t => by simp; apply erasure_subst_ty
| .tbind .allc _ t => by simp[Term.erase]
| .tbind .lamt _ t => by simp[Term.erase]; apply erasure_subst_ty
| .mtch m n vm pmn vn => by
    simp[Term.erase]; apply And.intro; funext;
    apply (erasure_subst_ty σ <$> vm)
    apply And.intro; funext;
    apply Pattern.erasure_subst
    funext;
    apply erasure_subst_ty
| .lam _ t => by simp[Term.erase]; apply erasure_subst_ty

theorem erasure_subst_ty_su (b : Term) (t : Ty):
  ‖b[su t ::+0σ]‖ = ‖b‖  := by apply erasure_subst_ty

@[simp]
theorem Subst.erasure_append {σ : Subst Term} {a : Action Term} :
  ‖a :: σ‖ = ‖a‖ :: ‖σ‖ := by
  simp[Erasure.erase, Subst.erase]
  congr
  funext n
  split <;> split
  case _ heq =>
    simp[Action.erase]
    split
    case _ n1 n2 _ _ n3 =>
      simp at heq
      simp[heq]
    contradiction
  case _ heq =>
    simp
    split
    case _ _ n1 n2 n3 _ _ h1 =>
      simp[h1] at heq
      simp[heq]
    case _ n1 n2 n3 _ _ h1 =>
      simp[h1] at heq
  case _ heq =>
    simp[Action.erase]
    split
    · simp at heq
    · injection heq; grind only
  case _ heq =>
    simp
    split
    case _ _ n1 n2 n3 _ _ h1 =>
      simp[h1] at heq
    case _ n1 n2 n3 _ _ h1 =>
      simp[h1] at heq
      simp[heq]

@[simp]
theorem Subst.erasure_cons {σ : Subst Term} : {ℓ : List Nat}  →
  ‖ℓ ++ σ‖ = ℓ ++ ‖σ‖
| .nil => by simp
| .cons h tl => by
  generalize hs : tl ++ ‖σ‖ = s
  let lem1 := Subst.erasure_cons (ℓ := tl) (σ := σ) 
  simp[Subst.append_ren_cons, lem1]
  congr

@[simp]
theorem Subst.erasure_compose_ren_right {σ : Subst Term} {r : Ren Term}:
  ‖σ ∘ r‖  = ‖σ‖ ∘ ‖r‖ := by 
  simp[Erasure.erase, Subst.erase, Subst.compose_ren_right]
  funext x
  cases σ.act x <;> simp[Ren.erase]
  apply Term.erasure_rmap

@[simp]
theorem Subst.erasure_hcompose_ren {σ : Subst Term} {r : Ren Ty}:
  ‖σ ◾r‖  = ‖σ‖ := by 
  simp[Erasure.erase, Subst.erase]
  funext x
  cases σ.act x <;> simp
  apply erasure_ren_ty

@[simp]
theorem Subst.erasure_hcompose {σ : Subst Term} {τ : Subst Ty}:
  ‖σ ◾τ‖  = ‖σ‖ := by 
  simp[Erasure.erase, Subst.erase]
  funext x
  cases σ.act x <;> simp
  apply erasure_subst_ty

theorem Subst.erasure_sub_lift (σ : Subst Term) (n : Nat):
  ‖σ.lift n‖ = ‖σ‖.lift n := by 
  simp[Erasure.erase, Subst.erase, Subst.lift]
  funext n
  split <;> split <;> try simp <;> try grind only
  split <;> try simp
  case _ _ _ h1 hn _ _ h2  =>
    simp[hn] at h1
    simp[h2] at h1
    simp[h1]
  case _ _ _ h1 hn _ _ h2  =>
    simp[hn] at h1
    simp[h2] at h1
  case _ _ _ h1 h2  =>
    simp[h2] at h1
    split <;> try simp
    case _ _ _ _ heq => simp[heq] at h1
    case _ _ _ _ heq => 
      simp[heq] at h1
      simp[←h1]
      apply Term.erasure_rmap

@[simp]
theorem Subst.erasure_lift_congr (σ1 σ2 : Subst Term) :
  ‖σ1‖ = ‖σ2‖ → ‖σ1.lift‖ = ‖σ2.lift‖ := by
  intros h
  simp
  simp[h]

@[simp]
theorem Subst.erasure_hcompose_congr (σ1 σ2 : Subst Term) (τ : Subst Ty) :
  ‖σ1‖ = ‖σ2‖ → ‖σ1 ◾τ‖ = ‖σ2 ◾ τ‖ := by
  intros h
  simp
  simp[h]

@[simp]
theorem Term.erasure_smap_congr {σ1 σ2 : Subst Term} {t : Term} :
  ‖σ1‖ = ‖σ2‖ →
  ‖t[σ1]‖ = ‖t[σ2]‖ := by
  intros h
  match t with
  | #x =>
    simp
    simp[Erasure.erase, Subst.erase] at h
    replace h := congrFun h  x
    split at h <;> split at h <;> try contradiction
    case _ => grind only
    case _ _ h1 _ _ h2 =>
      injection h with a_eq
      simp[h1, h2, a_eq]
  | d#x | .ctor0 .. => rfl
  | .spctor .. =>
    simp[Term.erase]
    funext n <;> apply Term.erasure_smap_congr h
  | .ctor1 (.prj n) .. => 
    simp[Term.erase]
    apply Term.erasure_smap_congr h 
  | .ctor1 (.appt _) .. =>
    simp[Term.erase]
    apply Term.erasure_smap_congr
    simp[h]
  | .ctor2 .app .. => 
    simp[Term.erase]
    apply And.intro <;> apply Term.erasure_smap_congr h
  | .ctor2 .apptc .. => simp[Term.erase]
  | .lam x t =>
    simp[Term.erase]
    let lem1 : ‖σ1.lift‖ = ‖σ2.lift‖ := Subst.erasure_lift_congr σ1 σ2 h
    let lem2 := Term.erasure_smap_congr lem1 (t := t)
    simp at lem2
    simp[lem2]
  | .tbind .lamt .. =>
    simp[Term.erase]
    apply Term.erasure_smap_congr
    simp[h]
  | .tbind .allc .. => simp[Term.erase]
  | .cast .. =>
    simp[Term.erase]
    apply Term.erasure_smap_congr h
  | .mtch m n vm pmn .. =>
    simp[Term.erase]
    apply And.intro
    funext n
    apply Term.erasure_smap_congr h
    funext n
    · apply Term.erasure_smap_congr
      simp[h]

theorem erasure_lift_weaken
  {σ1 σ2 : Subst Term} 
  (n : Nat) (t : Term) :
  ‖σ1‖ = ‖σ2‖ →
  ‖t[(σ1.lift n)]‖ = ‖t[σ2.lift n]‖ := by
  intros h
  simp
  apply Term.erasure_smap_congr
  let lem1 := Subst.erasure_cons (ℓ := 0..n) (σ := σ1 ∘ Ren.add Term n)
  let lem2 := Subst.erasure_cons (ℓ := 0..n) (σ := σ2 ∘ Ren.add Term n)
  let lem3 := Subst.erasure_compose_ren_right (σ := σ1) (r := Ren.add Term n)
  let lem4 := Subst.erasure_compose_ren_right (σ := σ2) (r := Ren.add Term n)
  simp[lem1, lem2, lem3, lem4, h]

theorem erasure_hcompose_ren (r : Ren Ty) (σ : Subst Term) {t : Term} :
  ‖t[σ ◾ r]‖ = ‖t[σ]‖ := by 
  apply Term.erasure_smap_congr
  simp

theorem erasure_sub_unit (σ : Subst Untyped.Term) :
  (λ#0)[σ] = λ#0 := by
  simp[LeanSubst.smap, Untyped.Term.from_action]

-- TODO: simplify using smap_congr!
theorem erasure_hcompose (τ : Subst Ty) (σ : Subst Term) : {t : Term} →
  ‖t[σ ◾ τ]‖ = ‖t[σ]‖
| #x => by 
  simp
  have lem1 := erasure_subst_ty (b := σ.act x)
  simp at lem1
  simp[lem1]
| d#x | .ctor0 .. => by simp
| .spctor .. => by
  simp[Term.erase]
  funext n
  apply erasure_hcompose
| .ctor1 v _ => by
  simp
  cases v <;> simp[Term.erase] <;> apply erasure_hcompose
| .ctor2 .app t1 t2 => by
  simp[Term.erase]
  apply And.intro
  iterate 2 apply erasure_hcompose
| .ctor2 .apptc t1 t2 => by simp[Term.erase]
| .lam _ t => by 
  simp[Term.erase]
  let lem1 := erasure_hcompose (t := t) (σ := σ.lift)
  simp at lem1
  apply lem1
| .tbind .lamt _ t => by
  simp[Term.erase]
  let lem1 := erasure_hcompose (t := t) (τ := τ ∘ Ren.succ Ty) σ
  let lem2 := erasure_hcompose_ren (r := Ren.succ Ty)
  simp at lem1
  simp at lem2
  simp[lem1, lem2]
| .tbind .allc _ _ => by simp[Term.erase]
| .cast .. => by simp; apply erasure_hcompose
| .mtch n m vn pmn vm => by
  simp[Term.erase]
  apply And.intro
  · funext
    apply erasure_hcompose
  · funext k
    apply Term.erasure_smap_congr
    simp

@[simp]
theorem erasure_smap (σ : Subst Term) (t : Term) :
  ‖t[σ]‖ = ‖t‖[‖σ‖]   :=
  match t with
  | #x => by
    simp[Term.erase, LeanSubst.smap]
    simp[Erasure.erase, Subst.erase]
    cases σ.act x <;> simp <;> trivial
  | d#_ | .ctor0 _ => by rfl
  | .spctor _ _ _ _ vn => by
    simp[Term.erase, LeanSubst.smap]
    funext n
    apply erasure_smap σ (vn n)
  | .ctor1 (.appt _) t => by
    simp[Term.erase, LeanSubst.smap]
    apply And.intro
    case _ => apply erasure_smap
    rfl
  | .ctor1 (.prj _) _ => by simp; apply erasure_smap
  | .ctor2 .app t1 t2 => by
    simp[Term.erase, LeanSubst.smap]
    apply And.intro <;> apply erasure_smap
  | .ctor2 .apptc _ _ => by rfl
  -- Very similar structure with
  -- lamt and mtch, except
  -- at the very end.
  | .lam a t => by
    simp[Term.erase]
    let lem1 := erasure_smap (t := t) (σ := σ.lift)
    simp at lem1
    simp[LeanSubst.smap]
    congr 1
  | .tbind .allc _ t => by
    simp[Term.erase]
    apply erasure_sub_unit ‖σ‖
  | .tbind .lamt _ t => by
    simp[Erasure.erase, Term.erase]
    congr 1
    have lem1 := erasure_hcompose_ren (Ren.succ _) σ (t := t)
    simp at lem1
    simp[lem1]
    apply erasure_smap
  | .cast _ _ _ => by simp; apply erasure_smap
  | .mtch n m vn pmn vm => by
    simp[LeanSubst.smap, Term.erase]
    apply And.intro
    case _ =>
      funext ⟨i, lt⟩
      apply erasure_smap σ (vn ⟨i, lt⟩)
    case _ =>
      funext k
      let lem1 := erasure_smap
        (σ := σ.lift (pmn k).bind ◾(@Subst.add Ty (pmn k).bind_type))
        (t := vm k)
      simp[Erasure.erase, LeanSubst.smap] at lem1
      simp[lem1]
      generalize udef : ((_ : List Nat) ++  σ ∘ Ren.add Term _) = u
      generalize zdef : Subst.add Ty _ = z
      let lem2 := Subst.erasure_hcompose (σ := u) (τ := z)
      let lem3 := Subst.erasure_sub_lift (σ := σ) (n := (pmn k).bind)
      let lem4 := Pattern.erasure_bind (p := pmn k)
      subst u
      simp[Erasure.erase] at lem2
      simp[Erasure.erase] at lem3
      simp[Erasure.erase] at lem4
      congr
      simp[lem2, lem3]
      congr
      simp[lem4]

theorem erasure_su_cons : {t : Term} →
  ‖su t :: Subst.id Term‖ = su ‖t‖  :: Subst.id Untyped.Term
| #x => by
  simp[Subst.cons, Erasure.erase, Subst.erase]
  funext n
  split
  case _ => grind only
  case _ t heq =>
    cases t <;> try grind
| d#x => by
  simp[Subst.cons, Erasure.erase, Subst.erase]
  funext n
  split
  case _ => grind only
  case _ t heq => cases t <;> try grind only
| .spctor .. => by
  try simp[Subst.cons, Erasure.erase, Subst.erase]
  funext n
  repeat split <;> try grind only
| .ctor0 a => by
  simp[Subst.cons, Erasure.erase, Subst.erase]
  funext n
  split; split <;> grind only
  case _ _ t heq =>
    rw[←Action.erasure_su_simp, ←heq]
    split <;> simp_all
    simp[←heq, Erasure.erase, Action.erase]
| .lam b .. => by
  simp[Subst.cons, Erasure.erase, Subst.erase]
  funext
  repeat split <;> try grind only
| .ctor1 .. | .ctor2 .. | .tbind .. => by
  try simp[Subst.cons, Erasure.erase, Subst.erase]
  funext n
  repeat split <;> grind only
| .cast .. | .mtch .. => by
  try simp[Subst.cons, Erasure.erase, Subst.erase]
  funext n
  cases n <;> try simp

theorem erasure_sub_tm_su (b : Term) :
  ‖b[su t :: Subst.id Term]‖
  = ‖b‖[su ‖t‖  :: Subst.id Untyped.Term] := by
    rw[erasure_smap (su t :: Subst.id Term) b]
    rw[erasure_su_cons]
