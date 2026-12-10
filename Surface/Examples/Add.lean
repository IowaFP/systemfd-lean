import Surface.Global
import Surface.Term

import Translation.Global
import Translation.Term
import Surface.Examples.Common

namespace Surface.Examples.Add

def benv_ord : GlobalEnv := [
  -- instance Add m n p => Add (Succ m) n (Succ p)
  .instDecl "AddSuccMN" ⟨3, #(★, ★, ★), 2, #(★, ★),
         3, #(t#4 ~[★]~ (gt#"Succ" • t#1), t#2 ~[★]~ (gt#"Succ" • t#0), ((gt#"Add" • t#1) • t#3) • t#0),
         ((gt#"Add" • t#4) • t#3) • t#2⟩ [],

  -- instance Add Zero m m
  .instDecl "AddZeroM" ⟨3, #(★, ★, ★), 0, #(),
           2, #(t#2 ~[★]~ gt#"Zero", t#0 ~[★]~ t#1), ((gt#"Add" • t#2) • t#1) • t#0⟩ [],

  -- class Add a b c | a b -> c
  .classDecl "Add" #(★, ★, ★) [("fdAdd", [1,2], 0)] [] [],

  -- class Even n b | n -> b
  .classDecl "Even" #(★, ★) [("fdEven", [1], 0)] [] [],

  -- class Odd n b | n -> b
  .classDecl "Odd" #(★, ★) [("fdOdd", [1], 0)] [] [],

  -- data Suc n
  .data (n := 0) "Succ" (★ -:> ★) #(),

  -- data Zero
  .data (n := 0) "Zero" ★ #(),

  ]

-- #eval benv_ord
-- #eval  Translation.translate_SI benv_ord
-- #eval do
--   let benv' <- (Translation.translate_SI benv_ord)
--   Translation.translate_IC benv'

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let ZeroPlusThree <- Translation.Core.Ty.synth_term  benv' [] [] (((gt#"Add" • (gt#"Zero")) • three) • three)
  return ZeroPlusThree.1).isOk

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let one : Core.Ty := gt#"Succ" • gt#"Zero"
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let OnePlusThree <- Translation.Core.Ty.synth_term  benv' [] [] (((gt#"Add" • one) • three) • (gt#"Succ" • three))
  return OnePlusThree.1).isOk

#guard (do
  let benv' <- (Translation.translate_SI benv_ord)
  let benv' <- Translation.translate_IC benv'
  let one : Core.Ty := gt#"Succ" • gt#"Zero"
  let three : Core.Ty := gt#"Succ" • (gt#"Succ" • (gt#"Succ" • gt#"Zero"))
  let OnePlusThree <- Translation.Core.Ty.synth_term  benv' [] [] (((gt#"Add" • one) • three) • three)
  return OnePlusThree.1).isNotOk

end Surface.Examples.Add
