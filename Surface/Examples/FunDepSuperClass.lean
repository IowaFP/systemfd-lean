
import Surface.Global
import Surface.Term

import Translation.Global
import Translation.Term
import Core.Ty.Unify
import Core.Ty.Match

import Surface.Examples.Maybe

namespace Surface.Examples.FunDepSuperClass

open Lilac
open LeanSubst

def TypeFunctionCtx : GlobalEnv := [

  -- fnot : ∀ a. F Int a => a -> a
  -- fnot = Λ ★. λ F Int a. not
  -- .defn "fnot" (∀[★] (((gt#"F" • gt#"Int") • t#0) -:> t#0 -:> t#0))
  --       (Λˢ[★]λˢ[((gt#"F" • gt#"Int") • t#0)] (g`#"not" `•ᵤ #() `•ₑ #() `•ₜ .nil)),

  -- class F t u => C t
  .classDecl "C" #(★, ★) [] [("supC", "F", [1, 0])] [],
  -- currently all kinds are applied to C, we need to restrict it to some kinds to C

  -- inst F a b => F (Maybe a) (Maybe b)
  .instDecl "FMM" ⟨2 , #(★, ★), 2, #(★, ★),
          3, #(t#3 ~[★]~ (gt#"Maybe" • t#1), t#2 ~[★]~ (gt#"Maybe" • t#0), (gt#"F" • t#1) • t#0),
             ((gt#"F" • t#3) • t#2)⟩ [],

  -- inst F Int Bool
  .instDecl "FIB" ⟨2, #(★, ★), 0, #(), 2, #(t#1 ~[★]~ gt#"Int", t#0 ~[★]~ gt#"Bool"), (gt#"F" • t#1) • t#0⟩ [],

  -- class F a b | a -> b
  .classDecl "F" #(★, ★) [⟨"fdF", [1], 0⟩] [] [],

  -- data Int
  .data "Int" ★ #()

  ] ++ Surface.Examples.Maybe.mbenv


#eval TypeFunctionCtx
#eval Translation.translate_SI TypeFunctionCtx
#eval do
  let benv' <- Translation.translate_SI TypeFunctionCtx
  Translation.translate_IC benv'


#guard (do
  let benv' <- Translation.translate_SI TypeFunctionCtx
  let Γ <- Translation.translate_IC benv'
  return Γ.wf_globals).isOk

#guard (do
  let benv' <- Translation.translate_SI TypeFunctionCtx
  let Γ <- Translation.translate_IC benv'
  return Γ.check_open_exhaustive).isOk


end Surface.Examples.FunDepSuperClass
