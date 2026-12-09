import Surface.Global
import Surface.Term

import Translation.Global
import Translation.Term
import Surface.Examples.Common
import Surface.Examples.Boolean
import Surface.Examples.Maybe

namespace Surface.Examples.OddEven

def benv_ord : GlobalEnv := [

  .instDecl "OddSucc" ⟨1, #(★), 1, #(★), 2, #(t#1 ~[★]~ (gt#"Succ" • t#0), gt#"Even" • t#0), gt#"Odd" • t#0⟩ [],

  .instDecl "EvenSucc" ⟨1, #(★), 1, #(★), 2, #(t#1 ~[★]~ (gt#"Succ" • t#0), gt#"Odd" • t#0), gt#"Even" • t#0⟩ [],

  .instDecl "EvenZero" ⟨1, #(★), 0, #(), 1, #(t#0 ~[★]~ gt#"Zero"), gt#"Even" • t#0⟩ [],

  .classDecl "Even" #(★) [] [] [],

  .classDecl "Odd" #(★) [] [] [],

  -- data Suc n
  .data (n := 0) "Succ" (★ -:> ★) #(),

  -- data Zero
  .data (n := 0) "Zero" ★ #(),

  ] ++ Surface.Examples.Maybe.mbenv

#eval benv_ord
#eval  Translation.translate_SI benv_ord
#eval do
  let benv' <- (Translation.translate_SI benv_ord)
  Translation.translate_IC benv'

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let isOddThree <- Translation.Core.Ty.synth_term  benv' [] [] (gt#"Odd" • three)
  return isOddThree.1).isOk

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let isOddThree <- Translation.Core.Ty.synth_term  benv' [] [] (gt#"Even" • three)
  return isOddThree.1).isNotOk


end Surface.Examples.OddEven
