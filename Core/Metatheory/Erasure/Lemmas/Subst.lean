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

theorem erasure_append_weaken {σ1 σ2 : Subst Term} {a : Action Term} {t : Term} :
  ‖t[σ1]‖ = ‖t[σ2]‖ → ‖t[a :: σ1]‖ =  ‖t[a :: σ2]‖ := by
  intros h
  sorry
  -- induction ℓ with
  -- | nil => simp[h]
  -- | cons hd tl ih =>
  --   match t with
  --   | #x =>
  --     simp[Erasure.erase]
  --     sorry
  --   | .mtch n m vm pmn vn =>
  --     simp
  --     sorry
  --   | _ => sorry
  --
theorem erasure_cons_weaken {σ1 σ2 : Subst Term} (ℓ : List Nat) (t : Term) :
  ‖t[σ1]‖ = ‖t[σ2]‖ → ‖t[ℓ ++ σ1]‖ =  ‖t[ℓ ++ σ2]‖ := by
  intros h
  induction ℓ with
  | nil => simp[h]
  | cons hd tl ih =>
    simp[erasure_append_weaken ih]

theorem erasure_hcompose_weaken (σ1 σ2 : Subst Term) (τ : Subst Ty) : {t : Term} →
  ‖t[σ1]‖ = ‖t[σ2]‖ → ‖t[σ1 ◾τ]‖ =  ‖t[σ2 ◾τ]‖
| _ => sorry

theorem erasure_compose_ren_right_weaken (σ1 σ2 : Subst Term) (τ : Subst Ty) : {t : Term} →
  ‖t[σ1]‖ = ‖t[σ2]‖ → ‖t[σ1 ◾τ]‖ =  ‖t[σ2 ◾τ]‖
| _ => sorry

theorem erasure_mtch_weaken
  {σ1 σ2 : Subst Term} 
  (ℓ : List Nat) (r : Ren Term) (q : Subst Ty) (t : Term) :
  ‖t[σ1]‖ = ‖t[σ2]‖ →
  ‖t[(ℓ ++ σ1 ∘ r) ◾ q]‖  = ‖t[(ℓ ++ σ2 ∘ r) ◾ q]‖ := by 
  sorry

theorem erasure_hcompose_ren (r : Ren Ty) (σ : Subst Term) : {t : Term} →
  ‖t[σ ◾ r]‖ = ‖t[σ]‖
| #x => by 
  simp
  have lem1 := erasure_ren_ty (t := σ.act x) (r := r)
  simp at lem1
  simp[lem1]
| d#x | .ctor0 .. => by simp
| .ctor1 v _ => by
  cases v <;> simp[Term.erase] <;> apply erasure_hcompose_ren
| .ctor2 .app t1 t2 => by
  simp[Term.erase]
  apply And.intro
  iterate 2 apply erasure_hcompose_ren
| .spctor .. => by
  simp[Term.erase]
  funext n
  apply erasure_hcompose_ren
| .ctor2 .apptc t1 t2 => by simp[Term.erase]
| .lam _ t => by 
  simp[Erasure.erase, Term.erase]
  let lem1 := erasure_hcompose_ren (t := t) (σ := σ.lift)
  simp at lem1
  apply lem1
| .tbind .lamt _ t => by
  simp[Term.erase]
  let lem1 := erasure_hcompose_ren (r ∘ Ren.succ Ty) σ (t := t)
  let lem2 := erasure_hcompose_ren (Ren.succ Ty) σ (t := t)
  simp at lem1
  simp at lem2
  simp[lem1, lem2]
| .tbind .allc _ _ => by simp[Term.erase]
| .cast .. => by simp; apply erasure_hcompose_ren
| .mtch n m vm pmn vn => by
  simp[Erasure.erase, Term.erase]
  apply And.intro
  · funext
    apply erasure_hcompose_ren
  · funext k
    apply erasure_mtch_weaken
    apply erasure_hcompose_ren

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

theorem erasure_sub_unit (σ : Subst Untyped.Term) :
  (λ#0)[σ] = λ#0 := by
  simp[LeanSubst.smap, Untyped.Term.from_action]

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
| .mtch n m vm pmn vn => by
  simp[Term.erase]
  apply And.intro
  · funext
    apply erasure_hcompose
  · funext k
    -- generalize hs : (0..(pmn k).bind ++ (σ ◾ τ) ∘ Ren.add Term (pmn k).bind) = s
    let lem3 := erasure_hcompose (τ := τ) (σ := σ) (t := vn k)
    -- simp at lem3
    sorry
-- | #x => by
--   simp


--   sorry`
-- | _ => sorry

-- set_option pp.notation false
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
    simp[lem1]
    simp[LeanSubst.smap]
    congr 1
    simp[Subst.cons, Erasure.erase, Subst.erase]
    funext n
    cases n <;> try simp
    case _ n' =>
      cases σ.act n' <;> try simp
      apply Term.erasure_rmap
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
  | .mtch n m vn pnm vm => by
    simp[LeanSubst.smap, Term.erase]
    apply And.intro
    case _ =>
      funext ⟨i, lt⟩
      apply erasure_smap σ (vn ⟨i, lt⟩)
    case _ =>
      funext k
      generalize hms :
        (0..(pnm k).bind ++ σ ∘ Ren.add Term (pnm k).bind) = σk
      generalize hts :
        Subst.add Ty (pnm k).bind_type = τk
      let lem1 := erasure_hcompose (σ := σk) (τ := τk) (t := (vm k))
      simp[LeanSubst.smap] at lem1
      rw[lem1]
      let lem2 := erasure_smap (σ := σk) (t := (vm k))
      simp[LeanSubst.smap] at lem2
      rw[lem2]
      repeat sorry
      -- generalize hs :
      --   (0..(pnm k).bind ++ σ ∘ Ren.add Term (pnm k).bind) ◾ Subst.add Ty (pnm k).bind_type = σk
      -- let lem1 := erasure_smap σk (vm k)
      -- simp[LeanSubst.smap] at lem1
      -- simp[lem1]
      -- congr 1
      -- simp
      -- funext n
      repeat sorry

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
