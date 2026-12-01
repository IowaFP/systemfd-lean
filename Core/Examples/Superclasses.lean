import Core.Ty
import Core.Term
import Core.Global
import Core.Vec

import Core.Eval.BigStep
import Core.Eval.SmallStep
import Core.Infer.Type
import Core.Infer.Global

import Core.Examples.Common
import Core.Examples.Boolean
import Core.Examples.Ordering

open Lilac
open LeanSubst

namespace Core.Examples

def SCCtx : GlobalEnv := [

  .inst "eqOfOrd" #(⟨"OrdBy", 1, #(t#0), 0, 1⟩) (inst! "EqOfOrd" #(t#0) #() #(inst! "OrdBy" #(t#0) #() #(#0).to).to),
  .inst "compare" #(⟨"OrdBy", 1, #(t#0), 0, 1⟩) #0,
  .octor "OrdBy" ⟨1, #(★), 0, #(), 1, #(t#0 -:> (t#0 -:> gt#"Ordering")), gt#"Ord" • t#0⟩,


  .inst "eqOfOrd" (#(⟨"OrdEither", 1, #(t#0), 2, 3⟩)) (
      let t3 := inst! "OrdEither" #(t#2) #(t#1, t#0) #(#2, #1, #0).to
      inst! "EqOfOrd" #(t#2) #() #(t3).to
   ),

  .inst "eqOfOrd" (#(⟨"OrdBool", 1, #(t#0), 0, 1⟩)) (inst! "EqBool" #(t#0) #() #(#0).to),

  -- eqOfOrd : ∀ t. Ord t ⇒ Eq t
  .openm "eqOfOrd" ⟨1, #(★), 0, #(), 1, #(gt#"Ord" • t#0), gt#"Eq" • t#0⟩,

  ] ++ OrdCtx


#guard SCCtx.wf_globals == some ()
#guard SCCtx.check_open_exhaustive == some ()

end Core.Examples
