import Core.Ty
import Core.Term
import Core.Global
import Common.Vec

import Core.Infer.Global
import Core.Examples.Common
import Core.Examples.Maybe

import Core.Synth
import Core.Ppcc.Basic
open LeanSubst


namespace Core.Examples


def TypeFunCtx : GlobalEnv := [

  .inst "fdF" #(⟨"FMM", 2, #(t#2, t#1), 2, 3⟩, ⟨"FIB", 2, #(t#2, t#0), 0, 2⟩)
        (openm! "loop" #(t#3 ~[★]~ t#2) #() #().to),


  .inst "fdF" #(⟨"FIB", 2, #(t#2, t#1), 0, 2⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩)
        (openm! "loop" #(t#3 ~[★]~ t#2) #() #().to),

  --   Λ t u v. λ d1 d2.
  --     If FMM[t][u] ← d1 then Λ a' b'. λ (h1: Maybe a' ~  t) (h2 : Maybe b' ~ u) (e1 : F a' b').
  --     If FMM[t][v] ← d2 then Λ a'' b''. λ (k1: Maybe a'' ~ t) (k2 : Maybe b'' ~ v) (e2 : F a'' b'').
  --     let j : (a' ~ a'') = (h1 ; sym k1).2
  --     let e1' : F a'' b' = e1 ▹ <F> `@c[ j ] `@c[<b'>]
  --       sym h2 ; <Maybe> `@c fdF[a''][b'][b''] e1' e2 ; k2
  .inst "fdF" #(⟨"FMM", 2, #(t#2, t#1), 2, 3⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩)
        (let sk1 := Term.mkApps d#"sym" [gt#"Maybe" • t#1, t#6] [#2]
        let t := Term.mkApps d#"seq" [gt#"Maybe" • t#3, t#6, gt#"Maybe" • t#1] [#5, sk1]
        let j := prj[1] t
        -- let j : (a' ~ a'') = (h1 ; sym k1).2
        let sh2 := Term.mkApps d#"sym" [gt#"Maybe" • t#2, t#5] [#4]
        let e1' := Term.cast t#0
                    ((d#"appc2").mkApps [gt#"F", gt#"F", t#3, t#1, t#2, t#2] [refl! gt#"F", j, refl! t#2])
                    #3
        -- let e1' : F a'' b' = e1 ▹ <F> `@c[ j ] `@c[<b'>]
        let e3 := (d#"appc").mkApps [gt#"Maybe", gt#"Maybe", t#2, t#0] [(refl! gt#"Maybe"), (openm! "fdF" #(t#1, t#2, t#0) #() #(e1', #0).to)]
        -- let e3 : Maybe b' ~ Maybe b'' = <Maybe> `@c fdF[a''][b'][b''] e1' e2
        (d#"seq").mkApps [t#5, gt#"Maybe" • t#2, t#4]
                  [sh2, (d#"seq").mkApps [gt#"Maybe" • t#2, gt#"Maybe" • t#0, t#4] [e3, #1]]),
         -- sym h2 ; e3 ; k2


  -- FMM : ∀ a b a' b'. Maybe a' ~ a → Maybe b' ~ b → F a' b' → F a b
  .octor "FMM" ⟨2 , #(★, ★), 2, #(★, ★),
          3, #((gt#"Maybe" • t#1) ~[★]~ t#3, (gt#"Maybe" • t#0) ~[★]~ t#2, (gt#"F" • t#1) • t#0),
             ((gt#"F" • t#3) • t#2)⟩,

  -- fdf : Λ t u v. λ (d1 : F t u)  (d2 : F t v).
  --       If FIB[t][u] ← d1 then λ (h1: Int ~ t) (h2 : Bool ~ u)
  --       If FIB[t][v] ← d2 then λ (k1: Int ~ t) (k2 : Bool ~ v)
  --          (sym h2) ; k2
  .inst "fdF"
        #(⟨"FIB", 2, #(t#2, t#1), 0, 2⟩, ⟨"FIB", 2, #(t#2, t#0), 0, 2⟩)
        (let t := ((d#"sym" •[gt#"Bool"]) •[t#1]) • #2
         ((((d#"seq" •[t#1]) •[gt#"Bool"]) •[t#0]) • t) • #0),

  -- FIB : ∀ t u. Int ~ t → Bool ~ u → F t u
  .octor "FIB" ⟨2, #(★, ★), 0, #(), 2, #(gt#"Int" ~[★]~ t#1, gt#"Bool" ~[★]~ t#0), (gt#"F" • t#1) • t#0 ⟩,

  -- open fdF : ∀ t u v. F t u → F t v → u ~ v
  .openm "fdF" ⟨3, #(★,★,★), 0, #(), 2, #( ((gt#"F" • t#2) • t#1), ((gt#"F" • t#2) • t#0)), t#1 ~[★]~ t#0⟩,

  -- F : ★ → ★ → ★
  .odata "F" (★ -:> (★ -:> ★)),

  .data 0 "Int" ★ #()   -- Int : ★
  ] ++ MaybeBoolCtx


#guard TypeFunCtx.wf_globals == some ()
#guard (GlobalEnv.check_open_exhaustive TypeFunCtx).isSome


-- f : ∀ t. F Int t → t → t
--   = Λ t λ (d : F Int t).
--     let h : Bool ~ t = fdF[Int][Bool][t](FIB [Int][Bool] <Int> <Bool>) d in
--     not ▹ <→> `@c h `@c h
def fnot := Λ[★]λ[(gt#"F" • gt#"Int") • t#0]λ[t#0]
            let iFIB := inst! "FIB" #(gt#"Int", gt#"Bool") #() (#(refl! gt#"Int", refl! gt#"Bool").to)
            let h := openm! "fdF" #(gt#"Int", gt#"Bool", t#0) #() #(iFIB, #1).to
            (Term.cast t#0 ((d#"arrowc").mkApps [gt#"Bool", t#0, gt#"Bool", t#0] [h, h]) notTerm) • #0

#guard (fnot.infer_type TypeFunCtx [] []) == some (∀[★] (((gt#"F" • gt#"Int") • t#0) -:> (t#0 -:> t#0)))


  --   Λ t u v. λ d1 d2.
  --     If FMM[t][u] ← d1 then Λ a' b'. λ (h1: Maybe a' ~  t) (h2 : Maybe b' ~ u) (e1 : F a' b').
  --     If FMM[t][v] ← d2 then Λ a'' b''. λ (k1: Maybe a'' ~ t) (k2 : Maybe b'' ~ v) (e2 : F a'' b'').
  --     let j : (a' ~ a'') = (h1 ; sym k1).2
  --     let e1' : F a'' b' = e1 ▹ <F> `@c[ j ] `@c[<b'>]
  --       sym h2 ; <Maybe> `@c fdF[a''][b'][b''] e1' e2 ; k2

-- #eval! do
--   match lookup "fdF" TypeFunCtx with
--   | some (.openm y ⟨_, Ks1, _, Ks2, n, Ts, R⟩) =>
--       if "fdF" == y then
--         let Δ := (Ks1.list ++ Ks2.list).reverse
--         let (ζ, Γ) <- pattern_binders (.data .opn) TypeFunCtx Δ n Ts #(⟨"FMM", 2, #(t#2, t#1), 2, 3⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩)

--         let sk1 := Term.mkApps d#"sym" [gt#"Maybe" • t#1, t#6] [#2]
--         let t := Term.mkApps d#"seq" [gt#"Maybe" • t#3, t#6, gt#"Maybe" • t#1] [#5, sk1]
--         let j := prj[1] t
--         -- let j : (a' ~ a'') = (h1 ; sym k1).2
--         let sh2 := Term.mkApps d#"sym" [gt#"Maybe" • t#2, t#5] [#4]

--         let e1' := Term.cast t#0
--                     ((d#"appc2").mkApps [gt#"F", gt#"F", t#3, t#1, t#2, t#2] [refl! gt#"F", j, refl! t#2])
--                     #3
--         -- let e1' : F a'' b' = e1 ▹ <F> `@c[ j ] `@c[<b'>]

--         let e3 := (d#"appc").mkApps [gt#"Maybe", gt#"Maybe", t#2, t#0] [(refl! gt#"Maybe"), (openm! "fdF" #(t#1, t#2, t#0) #() #(e1', #0).to)]
--         -- let e3 : Maybe b' ~ Maybe b'' = <Maybe> `@c fdF[a''][b'][b''] e1' e2

--         let e := (d#"seq").mkApps [t#5, gt#"Maybe" • t#2, t#4] [sh2, (d#"seq").mkApps [gt#"Maybe" • t#2, gt#"Maybe" • t#0, t#4] [e3, #1]]
--         --  sym h2 ; e3 ; k2



--         let R' := e.infer_type TypeFunCtx (ζ ++ Δ) Γ
--         return (ζ++Δ, Γ, e, R', R⟨Ren.add Ty ζ.length⟩, R' == R⟨Ren.add Ty ζ.length⟩)

--       else none
--   | _ => none


/-
some ([★, ★, ★, ★, ★, ★, ★],
 [gt#F • t#1 • t#0,
  (gt#Maybe • t#0) ~[★]~ t#2, -- Expected (gt#Maybe • t#0) ~[★]~ t#4
  (gt#Maybe • t#1) ~[★]~ t#4, -- Exptected (gt#Maybe • t#1) ~[★]~ t#6
  gt#F • t#3 • t#2,
  (gt#Maybe • t#2) ~[★]~ t#5,
  (gt#Maybe • t#3) ~[★]~ t#6])
-/

/-
some ([★, ★, ★, ★, ★, ★, ★],
 [gt#F • t#1 • t#0,
  (gt#Maybe • t#0) ~[★]~ t#2,
  (gt#Maybe • t#1) ~[★]~ t#4,
  gt#F • t#1 • t#0,
  (gt#Maybe • t#0) ~[★]~ t#3,
  (gt#Maybe • t#1) ~[★]~ t#4])
-/


  -- -- FMM : ∀ a b a' b'. Maybe a' ~ a → Maybe b' ~ b → F a' b' → F a b
  -- .octor "FMM" ⟨2 , #(★, ★), 2, #(★, ★),
  --         3, #((gt#"Maybe" • t#1) ~[★]~ t#3, (gt#"Maybe" • t#0) ~[★]~ t#2, (gt#"F" • t#1) • t#0),
  --            ((gt#"F" • t#3) • t#2)⟩,

-- #eval!
--   pattern_binders TypeFunCtx
--     [★, ★, ★] 2 #( ((gt#"F" • t#2) • t#1), ((gt#"F" • t#2) • t#0))
--     #(⟨"FMM", 2, #(t#2, t#1), 2, 3⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩)

--some ([], [gt#F • t#3 • t#2, gt#F • t#2 • t#1, gt#F • t#4 • t#3, gt#F • t#4 • t#3])
-- #eval!
--   pattern_binders TypeFunCtx
--   /- v  u  t           F       t      u       F        t      v   -/
--     [★, ★, ★] 2 #( ((gt#"F" • t#2) • t#1), ((gt#"F" • t#2) • t#0))
--   /-                t    u                         t    v           -/
--     #(⟨"FMM", 2, #(t#2, t#1), 2, 3⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩  /-  0    1    2    3   4  5  6       0               1             2         3           4             5     -/
    /- b'1  a'1  b'2  a'2  v  u  t     F 1 0   Maybe 0 ~ 4   Maybe 1 ~ 6   F 3 2   Maybe 2 ~ 5   Maybe 3 ~ 6 -/
/-
some ([★, ★, ★, ★],
 [gt#F • t#3 • t#2,
  (gt#Maybe • t#2) ~[★]~ t#4,
  (gt#Maybe • t#3) ~[★]~ t#6,
  gt#F • t#3 • t#2,
  (gt#Maybe • t#2) ~[★]~ t#5,
  (gt#Maybe • t#3) ~[★]~ t#6])
-/


-- #eval! do
--   match lookup "fdF" TypeFunCtx with
--   | some (.openm y ⟨_, Ks1, _, Ks2, n, Ts, R⟩) =>
--       if "fdF" == y then
--         let Δ := (Ks1.list ++ Ks2.list).reverse
--         let (ζ, Γ) <- pattern_binders TypeFunCtx Δ n Ts
--             #(⟨"FIB", 2, #(t#2, t#1), 0, 2⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩)
--         let t := openm! "loop" #(t#1 ~[★]~ t#0) #() #().to
--         let R' <- t.infer_type TypeFunCtx ζ Γ
--         -- R⟨Ren.add Ty ζ.length⟩, R' == R⟨Ren.add Ty ζ.length⟩)
--         return (ζ, Γ, R⟨Ren.add Ty ζ.length⟩, R')

--       else none
--   | _ => none

def Subst.unsafe_compose (σ1 σ2 : Subst Ty) : Subst Ty :=
  ⟨λ x => if (t#x)[σ1] != t#x then su (t#x)[σ1] else su (t#x)[σ2] ⟩


def Ty.ty_match : (τ1 τ2 : Core.Ty) -> Option (Subst Core.Ty)  -- τ1 is the template, τ2 is the "ground" term
| t#v, τ => return ⟨λ x => if x == v then .su τ else .su t#x⟩
| gt#x, gt#y => if x == y then return Subst.id Core.Ty else none
| (A -:> B), (A' -:> B')
| (.app A B), (.app A' B') => do
  let σ1 <- Ty.ty_match A A'
  let σ2 <- Ty.ty_match B B'
  return (Subst.unsafe_compose σ1 σ2)
| .eq K A B, .eq K' A' B' => do
  if K == K' then
  let σ1 <- Ty.ty_match A A'
  let σ2 <- Ty.ty_match B B'
  return (Subst.unsafe_compose σ1 σ2)
  else none
| _, _ => none

#eval do
   let σ1  <- Ty.ty_match t#2 t#1
   let σ2 <- Ty.ty_match t#1 t#2
   let σ := Subst.unsafe_compose σ1 σ2

   return repr ((t#1)[σ1])



#eval! do
  match lookup "fdF" TypeFunCtx with
  | some (.openm y ⟨_, Ks1, _, Ks2, 2, #(TsA, TsB ), _⟩) =>
      if "fdF" == y then
        let Δ := (Ks1.list ++ Ks2.list).reverse
        let (ζ, Γ) <- pattern_binders (.data .opn) TypeFunCtx Δ 2 #(TsA, TsB)
          #(⟨"FMM", 2, #(t#2, t#1), 2, 3⟩, ⟨"FMM", 2, #(t#2, t#0), 2, 3⟩)

        match h : TypeFunCtx.wf_globals with
        | some () =>
          have wf := wf_global_sound h
          let eG <- Core.Synth.EqGraph.process_tyenv TypeFunCtx wf (ζ ++ Δ) Γ
          -- let ⟨η, _⟩ <- eG.ask TypeFunCtx wf (ζ ++ Δ) Γ ★ (gt#"Maybe" • t#1) (gt#"Maybe" • t#3)
          -- let ⟨η, _⟩ <- eG.ask TypeFunCtx wf (ζ ++ Δ) Γ ★ (t#6) (t#6)
          -- let T1 := (gt#"F" • t#3) • t#2
          -- let T2 := (gt#"F" • t#1) • t#0
          -- let ⟨rep_T1, _, c1, _⟩ <- eG.get_rep_view_or_same wf T1
          -- let ⟨rep_T2, _, c2, _⟩ <- eG.get_rep_view_or_same wf T2


          -- let t1 := Term.cast t#0 c1 #3
          -- let t2 := Term.cast t#0 c2 #0

          -- let τ1 <- t1.infer_type TypeFunCtx (ζ ++ Δ) Γ
          -- let τ2 <- t2.infer_type TypeFunCtx (ζ ++ Δ) Γ

          -- let σ1 <- Ty.ty_match TsA rep_T1
          -- let σ2 <- Ty.ty_match TsB rep_T2

          -- let σ := Subst.unsafe_compose σ1 σ2

          -- let τsA_list := (List.range Ks1.length).reverse.map (λ x => (t#x)[σ])
          -- let ⟨_, τsA⟩ := Lilac.Vec.from_list τsA_list

          -- let t := openm! "fdF" τsA #() #(t1, t2).to
          -- let τ := t.infer_type TypeFunCtx (ζ ++ Δ) Γ

          let eG' := Core.Synth.improvement wf eG
          -- let candidates := Core.Synth.fundep_candidates wf eG


          return (-- repr rep_T1 ++ " " ++ repr TsA ++
                  -- Std.Format.line ++
                  -- repr rep_T2 ++ " " ++  repr TsB ++
                  -- Std.Format.line ++
                  -- repr τsA ++
                  -- Std.Format.line ++
                  -- -- repr t ++
                  -- Std.Format.line ++
                  -- repr τ ++
                  -- Std.Format.line ++
                  -- -- repr τsA
                  -- repr candidates ++
                  repr eG'
                  )
          -- return (repr (Δ ++ ζ) ++ Std.Format.line, repr Γ++ Std.Format.line,repr eG ++ Std.Format.line, repr τ1 ++ Std.Format.line, repr τ2 ++ Std.Format.line)
        | none => none

      else none
  | _ => none

end Core.Examples
