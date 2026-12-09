import Surface.Global
import Surface.Term

import Translation.Global
import Translation.Term
import Surface.Examples.Common
import Surface.Examples.Boolean
import Surface.Examples.Maybe

namespace Surface.Examples.OddEvenFun

def benv_ord : GlobalEnv := [

  -- instance Even n True => Odd (Succ n) True
  .instDecl "OddSucc" ⟨2, #(★, ★), 1, #(★),
            3, #(t#2 ~[★]~ (gt#"Succ" • t#0), t#1 ~[★]~ gt#"TrueT",
                (gt#"Even" • t#0) • t#1), (gt#"Odd" • t#2) • t#1⟩ [],

  -- instance Odd n True => Even (Suc n) True
  .instDecl "EvenSucc" ⟨2, #(★, ★), 1, #(★),
            3, #(t#2 ~[★]~ (gt#"Succ" • t#0), t#1 ~[★]~ gt#"TrueT",
                (gt#"Odd" • t#0) • t#1), (gt#"Even" • t#2) • t#1⟩ [],

  -- instance Even Zero True
  .instDecl "EvenZero" ⟨2, #(★, ★), 0, #(), 2, #(t#1 ~[★]~ gt#"Zero", t#0 ~[★]~ gt#"TrueT"),
            (gt#"Even" • t#1) • t#0⟩ [],

  -- class Even n b | n -> b
  .classDecl "Even" #(★, ★) [("fdEven", [1], 0)] [] [],

  -- class Odd n b | n -> b
  .classDecl "Odd" #(★, ★) [("fdOdd", [1], 0)] [] [],

  -- data Zero
  .data (n := 0) "FalseT" ★ #(),

  -- data True
  .data (n := 0) "TrueT" ★ #(),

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

#eval (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let One : Core.Ty := gt#"Succ" • gt#"Zero"
  let isOddOne <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"Odd" • One) • gt#"TrueT")
  return isOddOne.1)

#eval (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let zero : Core.Ty := gt#"Zero"
  let isEvenZero <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"Even" • zero) • gt#"TrueT")
  return isEvenZero.1)

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let isOddThree <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"Odd" • three) • gt#"TrueT")
  return isOddThree.1).isOk

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let isOddThree <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"EvenR" • three) • gt#"TrueT")
  return isOddThree.1).isNotOk


end Surface.Examples.OddEvenFun
