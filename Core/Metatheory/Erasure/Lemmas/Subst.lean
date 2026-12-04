import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped
import Core.Metatheory.Erasure.Definition

open Lilac
open LeanSubst
open List

namespace Core

theorem Pattern.erasure_subst (σ : Subst Ty) : (m : Nat) → (pmn : Pattern m) →
  ‖pmn.smap σ‖ = ‖pmn‖ 
| 0, .nil => by rfl
| n + 1, .cons _ _ => by
  simp
  apply Pattern.erasure_subst

theorem erasure_subst_ty (σ : Subst Ty) : (b : Term) → ‖b[σ]‖ = ‖b‖ 
| #x | d#x | .ctor0 _ => by rfl
| .spctor v s v1 v2 ts => by
  simp [Term.erase]; funext;
  apply ((fun b' => erasure_subst_ty σ b') <$> ts)
| .ctor1 (.appt _) b => by simp; apply erasure_subst_ty σ b
| .ctor1 (.prj n) b => by simp; apply erasure_subst_ty σ b
| .ctor2 .app t1 t2 => by
    simp
    apply And.intro <;> try apply erasure_subst_ty
| .ctor2 .apptc _ _ => by rfl
| .cast _ _ t => by simp; apply erasure_subst_ty
| .tbind .allc _ t => by simp
| .tbind .lamt _ t => by simp; apply erasure_subst_ty
| .mtch m n vm pmn vn => by
    simp; apply And.intro; funext;
    apply (erasure_subst_ty σ <$> vm)
    apply And.intro; funext;
    apply Pattern.erasure_subst
    funext;
    apply erasure_subst_ty
| .lam _ t => by simp; apply erasure_subst_ty

theorem erasure_subst_ty_su (b : Term) (t : Ty):
  ‖b[su t ::+0σ]‖ = ‖b‖  := by apply erasure_subst_ty

-- theorem erasure_prj_fvs :
--     sorry

-- TODO: add back notation in LHS.
-- theorem erasure_rmap_lam {r : Ren Term} : {t : Term} →
--   (t⟨0 :: r ∘ Ren.succ Term⟩).erase = ⟦t⟧⟨0 :: Ren.erase r ∘ Ren.succ
--   Untyped.Term⟩
-- | #x => rfl
-- | d#x => rfl
-- | .ctor0 .. => rfl
-- | .ctor1 v t =>
--   match v with
--   | .prj _ => erasure_rmap_lam (t := t)
--   | .appt a => by 
--     -- rw[←Term.erase]
--     simp[erasure_rmap_lam]
--     rfl
-- | λ[a'] t => by 
--   simp
--   repeat sorry
-- | _ => sorry

--  .lam _ t => by 
--   cases t with
--   | var x => rfl
--   | defn x => rfl
--   | ctor0 => rfl
--   | ctor1 v _ =>
--     cases v with
--     | prj => 
--       simp[rmap]
--       -- TODO: need to show 0 is free!
--       sorry
--     | appt  => 
--       -- TODO: need to show 0 is free!
--       simp
--       sorry
--   | _ => sorry

  -- TODO: show that 0 is free in b 
  -- (substitution has no var)
  -- See Apoorv lemma + erasure on substitution.
  -- Need to generalize to arbitrary number of typed lambdas AND patterns.
  -- Something similar to prove strengthening.
  -- Look at Core.Ty.FreeVars
  -- FV.var_not_in_one_more -> use this generalization



-- @[simp]
-- theorem Term.erasure_re_lift {σ : Ren Term} {t : Term} :
--   t[σ.lift].erase = ⟦t⟧[⟦σ.lift⟧] := by sorry

-- @[simp]
-- theorem Term.erasure_rmap {r : Ren Term} : {t : Term} →
--   ⟦t⟨r⟩⟧ = ⟦t⟧.rmap (Ren.erase r) := by
--     intro t
--     induction t generalizing r
--     case lam _ t ih =>
--       have lem1 := ih (r := r.lift)
--       simp at lem1
--       simp[lem1]
--       rfl
--     repeat sorry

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

  sorry
| .cast _ _ t => Term.erasure_rmap (t := t)
| .mtch  m n vm pmn vn => by
  simp
  funext
  apply And.intro
  funext
  apply Term.erasure_rmap
  funext k
  generalize he : (pmn k).bind = e
  -- TODO: probably need helper lemma here
  by_cases h0e : 0 < e
  · simp[Ren.range_lt_cons (h := h0e)]

    sorry
  · simp at h0e
    simp[h0e]
    apply Term.erasure_rmap

-- theorem erasure_subst_ren {σ : Subst Term} {r : Ren Term}:
--   ⟦σ ∘ r⟧ = ⟦σ⟧ ∘ ⟦r⟧ := by
--   simp[Subst.compose_ren_right]
--   funext x
--   cases σ.act x
--   case _ t => simp[Ren.erase]
--   case _ t => simp[LeanSubst.rmap]

-- TODO: need a way to keep track when a new variable
-- is *used* for terms vs types!
--
-- theorem erasure_sub_tm_ren {σ : Subst Term} {t : Term} :
--     ⟦t⟧[⟦re 0 :: σ ∘ Ren.succ Term⟧] =
--     ⟦t⟧[re 0 :: ⟦σ⟧ ∘ Ren.succ Untyped.Term] := by
--     generalize hs : re 0 :: σ ∘ Ren.succ Term = s
--     cases t <;> try simp[LeanSubst.smap] <;> try trivial
--     case _ a =>
--       split
--       case _ => 
--
--         sorry
--       case _ => sorry
--     repeat sorry
    -- Untyped.Term.smap
    --   (re 0 ::
    --     {
    --         inner := fun n =>
    --           match σ.inner n with
    --           | re n => re n
    --           | su t => su ⟦t⟧ } ∘
    --       Ren.succ Untyped.Term)
    --   ⟦t⟧ := by sorry

theorem erasure_sub_unit (σ : Subst Untyped.Term) :
  Untyped.Term.unit[σ] = .unit := by
  simp[LeanSubst.smap, Untyped.Term.from_action]


-- theorem erasure_sub_lift {σ : Subst Term} : {b : Term} →
--   ⟦b[re 0 :: +1σ]⟧ = ⟦b⟧[⟦σ.lift⟧]
-- | #x => by
--   simp
--   sorry
-- | _ => sorry

-- set_option pp.notation false
theorem erasure_smap (σ : Subst Term) (t : Term) :
  ‖t[σ]‖ = ‖t‖[‖σ‖]   := 
  match t with
  | #_ => by
    simp[LeanSubst.smap, Subst.act, SubstAction.act]
    split
    case _ heq => rw[heq]; trivial
    case _ heq => rw[heq]; trivial
  | d#_ | .ctor0 _ => by rfl 
  | .spctor _ _ _ _ vn => by
    simp[LeanSubst.smap]
    funext n
    apply erasure_smap σ (vn n)
  | .ctor1 (.appt _) t => by 
    simp[LeanSubst.smap]
    apply And.intro
    case _ => apply erasure_smap
    rfl
  | .ctor1 (.prj _) _ => by simp; apply erasure_smap
  | .ctor2 .app t1 t2 => by
    simp[LeanSubst.smap]
    apply And.intro <;> apply erasure_smap
  | .ctor2 .apptc _ _ => by rfl
  | .lam a t => by
    simp
    let lem1 := erasure_smap (t := t) (σ := σ.lift)
    simp at lem1
    simp[lem1]
    simp[LeanSubst.smap]
    congr 1
    simp[Subst.cons]
    funext n
    split; split
    grind only
    sorry
    sorry
    -- apply erasure_sub_lift
      -- induction t with
      -- | var x => 
      --   simp[LeanSubst.smap, Term.erase]
      --   cases x with
      --   | zero => simp[Untyped.Term.from_action]
      --   | succ x => 
      --     simp[LeanSubst.rmap]
      --     split <;> simp
      --     split <;> try simp
      --     case _ _ _ heq => 
      --       cases σ.act x
      --       case _ => sorry
      --       case _ => sorry
      --       sorry
      --     repeat sorry
      -- simp[LeanSubst.smap, Subst.erase, Subst.cons]
      -- generalize hs : (re 0 :: σ ∘ Ren.succ Term) = s
      -- have ih := erasure_sub_tm s t
      -- simp[LeanSubst.smap] at ih
      -- simp[ih]

      -- apply erasure_sub_tm_ren
  | .tbind .allc _ t => by
    simp[Subst.hcompose_ren]
    rw[←Untyped.Term.unit]
    apply erasure_sub_unit ‖σ‖
  | .tbind .lamt _ t => by
    simp[Subst.hcompose_ren]
    cases t <;> try simp
    repeat sorry
  | .cast _ _ _ => by simp; apply erasure_smap
  | .mtch n m vn pnm vm => by
    simp[LeanSubst.smap]
    apply And.intro
    case _ => 
      funext ⟨i, lt⟩ 
      apply erasure_smap σ (vn ⟨i, lt⟩)
    case _ =>
      funext k
      sorry

theorem erasure_su_cons : {t : Term} →
  ‖su t :: Subst.id Term‖ = su ‖t‖  :: Subst.id Untyped.Term
| #x => by
  simp[Subst.cons]
  funext n
  split
  case _ => grind only
  case _ t heq => 
    cases t <;> repeat grind only
    case var _ => 
      rw[Term.erase]
      grind only
| d#x => by
  simp[Subst.cons]
  funext n
  split
  case _ => grind only
  case _ t heq =>
    cases t <;> repeat grind only
    rw[Term.erase]
    grind only
| .spctor .. => by
  try simp[Subst.cons]
  funext n
  repeat split <;> repeat grind only
  case _ _ _ _ _ _ heq =>
    injection heq with a_eq
    simp[←a_eq]
| .ctor0 a => by
  simp[Subst.cons]
  funext n
  split; split <;> grind only
  case _ _ t heq =>
    rw[←Action.erasure_su_simp, ←heq]
    split <;> simp
| .lam b .. => by 
  simp[Subst.cons]
  funext n
  repeat split <;> repeat grind only
  case _ _ _ _ heq  => 
    split at heq
    simp[←Action.erasure_su_simp, ←heq]
    contradiction
| .ctor1 .. | .ctor2 .. | .tbind .. => by 
  try simp[Subst.cons]
  funext n
  repeat split <;> grind only
| .cast .. | .mtch .. => by
  try simp[Subst.cons]
  funext n
  cases n <;> try simp

theorem erasure_sub_tm_su (b : Term) :
  ‖b[su t :: Subst.id Term]‖
  = ‖b‖[su ‖t‖  :: Subst.id Untyped.Term] := by 
    rw[erasure_smap (su t :: Subst.id Term) b]
    rw[erasure_su_cons]


