import Surface.Global
import Surface.Term

import Translation.Global
import Translation.Term
import Surface.Examples.Common
import Surface.Examples.Boolean
import Surface.Examples.Maybe

namespace Surface.Examples.OddEvenRel

def benv_ord : GlobalEnv := [

  -- instance Even n b => Odd (Succ n) b
  .instDecl "OddSuccR" ⟨2, #(★, ★), 1, #(★),
            2, #(t#2 ~[★]~ (gt#"Succ" • t#0),
                (gt#"EvenR" • t#0) • t#1), (gt#"OddR" • t#2) • t#1⟩ [],

  -- instance Odd n b => Even (Suc n) b
  .instDecl "EvenSuccR" ⟨2, #(★, ★), 1, #(★),
            2, #(t#2 ~[★]~ (gt#"Succ" • t#0),
                (gt#"OddR" • t#0) • t#1), (gt#"EvenR" • t#2) • t#1⟩ [],

  -- instance Even Zero True
  .instDecl "EvenZeroR" ⟨2, #(★, ★), 0, #(), 2, #(t#1 ~[★]~ gt#"Zero", t#0 ~[★]~ gt#"TrueT"),
            (gt#"EvenR" • t#1) • t#0⟩ [],

  -- instance Odd Zero False
  .instDecl "OddZeroR" ⟨2, #(★, ★), 0, #(), 2, #(t#1 ~[★]~ gt#"Zero", t#0 ~[★]~ gt#"FalseT"),
            (gt#"OddR" • t#1) • t#0⟩ [],

  -- class EvenR n b
  .classDecl "EvenR" #(★, ★) [] [] [],

  -- class Odd n b
  .classDecl "OddR" #(★, ★) [] [] [],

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

#eval! (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let One : Core.Ty := gt#"Succ" • gt#"Zero"
  let isOddOne <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"OddR" • One) • gt#"TrueT")
  return isOddOne.1)

#eval! (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let zero : Core.Ty := gt#"Zero"
  let isEvenZero <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"EvenR" • zero) • gt#"TrueT")
  return isEvenZero.1)


#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let isOddThree <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"OddR" • three) • gt#"TrueT")
  return isOddThree.1).isOk

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let isOddThree <- Translation.Core.Ty.synth_term  benv' [] [] ((gt#"EvenR" • three) • gt#"TrueT")
  return isOddThree.1).isNotOk


end Surface.Examples.OddEvenRel
