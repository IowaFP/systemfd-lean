import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped

open Lilac
open LeanSubst
open List

namespace Core

/-- Erasure from a type in `Core` to `Untyped`.-/
class Erasure (T U : Type) where
  erase : T → U
notation "⟦" t "⟧" => Erasure.erase t

@[simp]
def Pattern.erase (pm : Pattern m) : Untyped.Pattern m :=
  pm.map (fun ⟨s, _, _, i, j⟩ => (s, i, j))

instance : Erasure (Pattern m) (Untyped.Pattern m)where
  erase := Pattern.erase

/--
Erases both types and coercions.
-/
@[simp]
def Term.erase : Term → Untyped.Term
  | #x => #x
  | d#x => d#x
  | spctor _ x _ _ ts => .spctor x (Term.erase <$> ts)
  | ctor0 (.refl _) => .unit
  | ctor1 (.appt _) b => .app b.erase .unit
  | ctor1 (.prj _) t => t.erase
  | ctor2 .app t1 t2 => .app t1.erase t2.erase
  | ctor2 .apptc _ _ => .unit
  | lam _ t => .lam t.erase
  | tbind .allc _ _ => .unit
  | tbind .lamt _ t => .lam t.erase
  | cast _ _ t => t.erase
  | mtch m n vm pmn vn => 
    .mtch m n (erase <$> vm) (Pattern.erase <$> pmn) (erase <$> vn)

instance : Erasure Term Untyped.Term where
  erase := Term.erase

@[simp]
def Constructor.erase (c : Constructor) : Untyped.Constructor :=
  let ⟨s, _, _, _, _, n, vm⟩ := c
  ⟨s, n, vm.map Term.erase⟩

instance : Erasure Constructor Untyped.Constructor where
  erase := Constructor.erase

@[simp]
def Global.erase : Global → Untyped.Global
| defn s _ t => .defn s t.erase
| inst s pm t => .inst s pm.erase t.erase
-- To simplify indexing,
-- use a dummy variant
| _ => .erased

@[simp]
def GlobalEnv.erase (G : GlobalEnv) := Global.erase <$> G

instance : Erasure GlobalEnv Untyped.GlobalEnv where
  erase := GlobalEnv.erase

@[simp]
def Action.erase : Action Term → Action Untyped.Term
| re n => re n
| su t => su t.erase

instance : Erasure (Action Term) (Action Untyped.Term) where
  erase := Action.erase

def Ren.erase (τ : Ren Term) : Ren Untyped.Term := ⟨τ.act⟩

instance : Erasure (Ren Term) (Ren Untyped.Term) where
  erase := Ren.erase

@[simp]
def Subst.erase (σ : Subst Term) : Subst Untyped.Term :=
  ⟨λ n =>
    match σ.act n with
    | re n => re n
    | su t => su t.erase
  ⟩

instance : Erasure (Subst Term) (Subst Untyped.Term) where
  erase := Subst.erase

-- TODO: make a typeclass
-- notation "⟦" e "⟧" => Term.erase e
-- notation "⟦" c "⟧" => Constructor.erase c
-- notation "⟦" g "⟧" => Global.erase g
-- notation "⟦" G "⟧" => GlobalEnv.erase G
-- notation "⟦" pm "⟧" => Pattern.erase pm
-- notation "⟦" pmn "⟧" => Pattern.erase <$> pmn
-- notation "⟦" τ "⟧" => Ren.erase τ
-- notation "⟦" σ "⟧" => Subst.erase σ
