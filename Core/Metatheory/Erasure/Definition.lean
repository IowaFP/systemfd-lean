import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped

open Lilac
open LeanSubst

namespace Core

/-- Erasure from a type in `Core` to `Untyped`.
The index `bigLams` tracks the number of Λ's
in the  -/
class Erasure (T : Type u)(U : outParam (Type v)) where
  erase :  T → U
scoped notation:max "‖" x "‖" => Erasure.erase x

instance {T : Type u} {U : Type v} [Erasure T U] : Erasure (Option T) (Option U) where
  erase v := v.map Erasure.erase

instance {T : Type u} {U : Type v} [Erasure T U] : Erasure (List T) (List U) where
  erase v := v.map Erasure.erase

instance {T : Type u} {U : Type v} [Erasure T U] : Erasure (Vec T n) (Vec U n) where
  erase v := v.map Erasure.erase

def Pattern.erase (pm : Pattern m) : Untyped.Pattern m :=
  pm.map (fun ⟨s, _, _, i, j⟩ => (s, i, j))

instance : Erasure (Pattern m) (Untyped.Pattern m) where
  erase := Pattern.erase


/--
Erases both types and coercions.
Here, `bigLams` is the number of Λs
that appear in the input.
-/
def Term.erase : Term → Untyped.Term
| #x => #x
| d#x => d#x
| spctor _ x _ _ ts => .spctor x (erase <$> ts)
| ctor0 (.refl _) => .unit
| ctor1 (.appt _) b => .app b.erase .unit
| ctor1 (.prj _) t => t.erase
| ctor2 .app t1 t2 => .app t1.erase t2.erase
| ctor2 .apptc _ _ => .unit
| lam _ t => .lam t.erase 
| tbind .allc _ _ => .unit
| tbind .lamt _ t => .lamt t.erase
| cast _ _ t => t.erase
| mtch m n vm pmn vn => 
  .mtch m n 
    (erase <$> vm)
    (Pattern.erase <$> pmn) 
    (erase <$> vn)


instance : Erasure Term Untyped.Term where
  erase := Term.erase

@[simp]
theorem erasure_lst_app [Erasure T U] {G G' : List T} :
  ‖G ++ G'‖ = ‖G‖  ++ ‖G'‖ := by apply List.map_append

@[simp]
theorem erasure_lst_cons [Erasure T U] {G : List T} :
  ‖g :: G‖ = ‖g‖ :: ‖G‖  := by apply List.map_cons

@[simp]
theorem erasure_lst_single [Erasure T U] {g : T} :
  ‖[g]‖ = [‖g‖] := by apply List.map_singleton

@[simp]
theorem erasure_get? [Erasure T U] {G : List T} {i : Nat} :
  ‖G[i]?‖ = ‖G‖[i]? := by simp[Erasure.erase]

instance {T : Type u} {U : Type v} [Erasure T U] : Erasure (Fun.Vec T n) (Fun.Vec U n) where
  erase v := fun n => Erasure.erase (v n)

@[simp] 
theorem Term.erasure_defn {t : Term} : Erasure.erase t = t.erase := by rfl

def Constructor.erase (c : Constructor) : Untyped.Constructor :=
  let ⟨s, _, _, _, _, n, vm⟩ := c
  ⟨s, n, vm.map Term.erase⟩

instance : Erasure Constructor Untyped.Constructor where
  erase := Constructor.erase

def Global.erase : Global → Untyped.Global
| defn s _ t => .defn s t.erase
| inst s pm t => .inst s pm.erase t.erase
-- To simplify indexing,
-- use a dummy variant
| _ => .erased

instance : Erasure Global Untyped.Global where
  erase := Global.erase

theorem Global.erasure_defn : Erasure.erase (Global.defn s a t) = .defn s t.erase := rfl
theorem Global.erasure_inst : Erasure.erase (Global.inst s pm t) = .inst s pm.erase t.erase := rfl

def Action.erase : Action Term → Action Untyped.Term
| re n => re n
| su t => su t.erase

instance : Erasure (Action Term) (Action Untyped.Term) where
  erase := Action.erase

def Ren.erase (τ : Ren Term) : Ren Untyped.Term := ⟨τ.act⟩

instance : Erasure (Ren Term) (Ren Untyped.Term) where
  erase := Ren.erase

def Subst.erase (σ : Subst Term) : Subst Untyped.Term :=
  ⟨λ n =>
    match σ.act n with
    | re n => re n
    | su t => su t.erase
  ⟩

instance : Erasure (Subst Term) (Subst Untyped.Term) where
  erase := Subst.erase

theorem Action.erasure_simp : Erasure.erase a = Action.erase a := rfl
theorem Action.erasure_ren_simp : Erasure.erase (re n : Action Term) = re n := rfl
theorem Action.erasure_su_simp : Erasure.erase (su t : Action Term) = su t.erase := rfl
theorem Ren.erasure_simp : Erasure.erase r = Ren.erase r := rfl
theorem Subst.erasure_simp : Erasure.erase s = Subst.erase s := rfl

@[simp]
theorem Constructor.erase_subst :
  ‖Constructor.subst ctors‖  =
  Untyped.Constructor.subst ‖ctors‖ := by
    induction ctors <;> try simp[Erasure.erase]
    trivial
    case _ _ _ ih =>
      simp[Erasure.erase] at ih
      unfold subst
      split <;> simp
      contradiction
      case _ hn heq => 
        simp at hn
        subst hn
        injection heq with _ a_eq tl_eq
        subst a_eq
        subst tl_eq
        simp[ih, Constructor.erase, Action.erase]
