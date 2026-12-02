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
  ⟦pmn.smap σ⟧ = ⟦pmn⟧
| 0, .nil => by rfl
| n + 1, .cons hd tl => by
  simp
  have ih := Pattern.erasure_subst σ n tl
  repeat sorry

theorem erasure_subst_ty (σ : Subst Ty) : (b : Term) → ⟦b[σ]⟧ = ⟦b⟧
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
    apply ((fun b' => erasure_subst_ty σ b') <$> vm)
    apply And.intro; funext;
    apply Pattern.erasure_subst
    funext;
    apply erasure_subst_ty
| .lam _ t => by simp; apply erasure_subst_ty

theorem erasure_subst_ty_su (b : Term) (t : Ty):
  ⟦b[su t::+0σ]⟧ = ⟦b⟧ := by apply erasure_subst_ty

theorem erasure_subst_cons {a : Action Term} {σ : Subst Term} :
  ⟦a :: σ⟧  = ⟦a⟧ :: ⟦σ⟧ := by 
  simp[Subst.cons]
  funext x
  cases x
  trivial
  case _ x => 
    split
    case _ a n heq =>
      rw[show re n = ⟦re n⟧ by simp]
      rw[←heq] 
      simp; trivial
    case _ a t heq => 
      -- TODO: determine why ⟦su t⟧
      -- is ambiguous
      rw[show su ⟦t⟧ = Action.erase (su t) by simp]
      rw[←heq]
      simp; trivial

-- TODO: determine why this isn't 
-- automatically used.
@[simp]
theorem erasure_subst_ren_n {n : Nat} :
  Action.erase (re n) = re n := by trivial

  -- TODO: show that 0 is free in b 
  -- (substitution has no var)
  -- See Apoorv lemma + erasure on substitution.
  -- Need to generalize to arbitrary number of typed lambdas AND patterns.
  -- Something similar to prove strengthening.
  -- Look at Core.Ty.FreeVars
  -- FV.var_not_in_one_more -> use this generalization
 
theorem erasure_ren {r : Ren Term} : Term →
  Term.erase (rmap r t) = rmap (Ren.erase r) t.erase
  | .tbind .lamt K t' => by simp[erasure_ren t']
  | .lam K t' => by simp[erasure_ren t']
  | _ => sorry

    -- case _ =>
    --   funext n
    --   apply erasure_ren
    -- case _ a t => 
    --   cases a <;> try simp <;> try apply erasure_ren
    -- case _ a t1 t2 =>
    --   cases a <;> try simp <;> try apply erasure_ren
    --   case app => 
    --     apply And.intro <;> try apply erasure_ren
    -- case _ a _ t => 
    --   cases a <;> try simp
    --   case lamt => 
    --      
    --     cases t <;> try simp <;> cases r <;> try simp[Ren.cons]
    --     case _ a act => 
    --       -- TODO: requires showing that act 0 = 0, act (n + 1) = act n + 1
    --       cases a <;> try simp
    --       repeat sorry
    --     repeat sorry
    -- case _ =>
    --   apply And.intro
    --   case _ =>
    --     funext
    --     apply erasure_ren
    --   case _ _ _ vm pmn vn =>
    --     funext i
    --     generalize hp : pmn i = p
    --     generalize hv : vn i = v
    --     repeat sorry

theorem erasure_subst_ren {σ : Subst Term} {r : Ren Term}:
  ⟦σ ∘ r⟧ = ⟦σ⟧ ∘ ⟦r⟧ := by
  simp[Subst.compose_ren_right]
  funext x
  simp[Subst.act, SubstAction.act]
  generalize zdef : σ.inner x = z
  cases z <;> try simp
  case _ t => 
    cases t
    case tbind =>
      simp
      sorry
    repeat sorry
  -- case _ t => apply erasure_ren
  repeat sorry

-- theorem erasure_sub_tm_lam (σ : Subst Term) :
--   ⟦(λ[a]t)[σ]⟧ = ⟦λ[a]t⟧[⟦σ⟧] := by
--   simp [LeanSubst.smap]
--   cases t
--   case _ => sorry
--   repeat sorry

theorem erasure_sub_tm_ren {σ : Subst Term} {t : Term} :
    ⟦t⟧[⟦re 0 :: σ ∘ Ren.succ Term⟧] =
    ⟦t⟧[re 0 :: ⟦σ⟧ ∘ Ren.succ Untyped.Term] := by
    generalize hs : re 0 :: σ ∘ Ren.succ Term = s
    cases t <;> try simp[LeanSubst.smap] <;> try trivial
    case _ a =>
      cases s.inner a <;> try simp
      case _ => 
        
        sorry
      case _ => 
        sorry
    repeat sorry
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
  simp[LeanSubst.smap]
  repeat sorry

#check @ re Untyped.Term

-- set_option pp.notation false
theorem erasure_sub_tm (σ : Subst Term) (b : Term) :
  ⟦b[σ]⟧ = ⟦b⟧[⟦σ⟧] := 
  match b with
  | #_ => by
    simp[LeanSubst.smap, Subst.act, SubstAction.act]
    split
    case _ heq => rw[heq]; trivial
    case _ heq => rw[heq]; trivial
  | d#_ | .ctor0 _ => by rfl 
  | .spctor _ _ _ _ vn => by
    simp[LeanSubst.smap]
    funext n
    apply erasure_sub_tm σ (vn n)
  | .ctor1 (.appt _) t => by 
    simp[LeanSubst.smap]
    apply And.intro
    case _ => apply erasure_sub_tm
    rfl
  | .ctor1 (.prj _) _ => by simp; apply erasure_sub_tm
  | .ctor2 .app t1 t2 => by
    simp[LeanSubst.smap]
    apply And.intro <;> apply erasure_sub_tm
  | .ctor2 .apptc _ _ => by rfl
  | .lam a t => by
      simp[LeanSubst.smap, Subst.erase]
      generalize hs : (re 0 :: σ ∘ Ren.succ Term) = s
      have ih := erasure_sub_tm s t
      simp[LeanSubst.smap] at ih
      rw[ih]
      subst s 
      apply erasure_sub_tm_ren
  | .tbind .allc _ t => by
    simp[Subst.hcompose_ren]
    rw[←Untyped.Term.unit]
    apply erasure_sub_unit ⟦σ⟧
  | .tbind .lamt _ t => by
    simp[Subst.hcompose_ren]
    sorry
  | .cast _ _ _ => by simp; apply erasure_sub_tm
  | .mtch n m vn pnm vm => by
    simp[LeanSubst.smap]
    apply And.intro
    case _ => 
      funext ⟨i, lt⟩ 
      apply erasure_sub_tm σ (vn ⟨i, lt⟩)
    case _ =>
      funext k
      sorry

theorem erasure_su_cons (t : Term) :
  ⟦su t :: Subst.id Term⟧ = su ⟦t⟧ :: Subst.id Untyped.Term := by
    cases t <;> try simp[Subst.cons] <;> funext n
    case var x =>
      -- TODO: turn into a tactic!
      split
      case _ => grind
      case _ t heq => 
        cases t <;> (try simp) <;> repeat grind
    case defn x =>
      split
      case _ => grind
      case _ t heq =>
        cases t <;> (try simp) <;> repeat grind
    case spctor =>
      repeat split <;> try simp <;> try repeat grind
      case _ heq =>
        split at heq <;> try simp
        case _ => 
          injection heq with heq
          rw[←heq]
          simp
        case _ => contradiction
    case ctor0 a =>
      split; split
      contradiction
      grind
      split
      case _ _ _ heq =>
        simp at heq
        cases a
        rw[←heq]
        simp
      contradiction
    case ctor1 a t =>
      repeat split <;> try simp <;> try repeat grind
    case ctor2 a t =>
      repeat split <;> try simp <;> try repeat grind
    case tbind =>
      repeat split <;> try simp <;> try repeat grind
    case lam =>
      repeat split <;> try simp
      contradiction
      grind
      split
      case _ heq =>
        split at heq
        injection heq with ht
        rw[←ht]
        simp
        contradiction
      contradiction
    case cast => cases n <;> try simp
    case mtch => cases n <;> try simp

theorem erasure_sub_tm_su (b : Term) :
  ⟦b[su t :: Subst.id Term]⟧
  = ⟦b⟧[su ⟦t⟧ :: Subst.id Untyped.Term] := by 
    rw[erasure_sub_tm (su t :: Subst.id Term) b]
    rw[erasure_su_cons]


