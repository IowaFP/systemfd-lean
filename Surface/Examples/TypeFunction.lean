
import Surface.Global
import Surface.Term

import Translation.Global
import Translation.Term
import Core.Ty.Unify
import Core.Ty.Match

import Surface.Examples.Maybe

namespace Surface.Examples.TypeFunction

open Lilac
open LeanSubst

def TypeFunctionCtx : GlobalEnv := [

  .defn "fnot" (∀[★] (((gt#"F" • gt#"Int") • t#0) -:> (t#0 -:> t#0))) (Λˢ[★]λˢ[((gt#"F" • gt#"Int") • t#0)] (g`#"not" `•ᵤ #() `•ₑ #() `•ₜ .nil)),

  .instDecl "FMM" ⟨2 , #(★, ★), 2, #(★, ★),
          3, #(t#3 ~[★]~ (gt#"Maybe" • t#1), t#2 ~[★]~ (gt#"Maybe" • t#0), (gt#"F" • t#1) • t#0),
             ((gt#"F" • t#3) • t#2)⟩ [],

  .instDecl "FIB" ⟨2, #(★, ★), 0, #(), 2, #(t#1 ~[★]~ gt#"Int", t#0 ~[★]~ gt#"Bool"), (gt#"F" • t#1) • t#0⟩ [],

  .classDecl "F" #(★, ★) [⟨"fdF", [1], 0⟩] [] [],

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


-- #eval
--   do
--   let benv' <- Translation.translate_SI TypeFunctionCtx
--   let G <- Translation.translate_IC benv'
--   match h : G.wf_globals with
--   | some () =>
--     have wf := Core.wf_global_sound h
--     let Δ := [★]
--     let Γ := [(gt#"F" • gt#"Int") • t#0]
--     let eG <- Translation.Option.toTM "buildEqGraph" $ Core.Synth.build_eq_graph G Δ Γ
--     let C := "F"
--     -- let fcs <- Translation.Option.toTM "FunDepCandidates" $ Core.Synth.fundep_candidates wf eG
--     let fcs : List (Core.Term × Core.Ty) <- Translation.Option.toTM "FunDepCandidates" $ G.foldlM (init := []) (λ acc x => match x with
--       | Core.Global.openm x ⟨_, Ks1, 0, #(), 2, #(T1, T2), τ1 ~[K]~ τ2⟩ => do
--         let (C, _) <- T1.spine
--         let (C2, _) <- T2.spine
--         if C == C2
--         then
--            let insts : List (Core.Term × Core.Ty) := G.filterMap (λ x => match x with
--            | Core.Global.octor x ⟨naI, Ks1I, nbI, Ks2I, ncI, TsI, RI⟩ => do
--              let (CI, _) <- RI.spine
--              if CI == C
--              then

--                let σsE := (TsI.map (λ τ => match τ with
--                            | Core.Ty.eq K τ τ' => (Core.Ty.unify τ' τ)-- .map (λ x : Finset Nat × Subst Core.Ty => x.2)
--                            -- TODO: Need to do some existential escape check?
--                            | _ => return (Subst.id Core.Ty))).sequence
--                let σsE' : Vec (Subst Core.Ty) ncI <- σsE
--                let σsE'': Subst Core.Ty := σsE'.foldr (init := Subst.id Core.Ty) (λ σ acc => Subst.compose acc σ)

--                let τsE := (List.range nbI).reverse.map (λ x => (t#x)[σsE''])
--                let ⟨_, τsE⟩ := Lilac.Vec.from_list τsE

--                let τsU := (List.range naI).reverse.map (λ x => (t#x)[σsE''])
--                let ⟨_, τsU⟩ := Lilac.Vec.from_list (τsU⟨Ren.add Core.Ty nbI⟩)

--                let TsI' := TsI.map (λ (x : Core.Ty) => x[σsE''])
--                let TsI' := TsI'.map (Core.Synth.synth_coercion_term G Δ Γ eG)
--                let TsI' <- TsI'.sequence

--                let t := inst! x τsU τsE TsI'.to

--                return (t, RI[σsE''])
--              else none
--            | _ => none)

--            let candidates : List ((Core.Term × Core.Ty) × (Core.Term × Core.Ty))
--             := let locals := Γ.zipIdx.map (λ x : (Core.Ty × Nat) => (#x.2, x.1))
--                (locals ++ insts).mkPairs

--            let candidates := candidates.filterMap ( λ p : (Core.Term × Core.Ty) × (Core.Term × Core.Ty) =>
--                match p.1.2.spine, p.2.2.spine with
--                | .some (C1, _), .some (C2, _) =>
--                  if C1 == C2 && C1 == C
--                  then do
--                    let ⟨T1r, _, c1, _⟩ <- eG.get_rep_view_or_same wf p.1.2
--                    let ⟨T2r, _, c2, _⟩ <- eG.get_rep_view_or_same wf p.2.2
--                    let ⟨supp1, σ1⟩ <- Core.Ty.ty_match T1 T1r
--                    let ⟨supp2, σ2⟩ <- Core.Ty.ty_match T2 T2r
--                    let σ <- Subst.paste supp1 supp2 σ1 σ2
--                    let τ1' := τ1[σ]
--                    let τ2' := τ2[σ]

--                    let c := eG.ask G wf Δ Γ K τ1' τ2'
--                    if c.isSome
--                    then none
--                    else
--                      let τs := (List.range Ks1.length).reverse.map (λ x => (t#x)[σ])
--                      let ⟨_, τs⟩ := Vec.from_list τs
--                      let t1 := Core.Term.cast t#0 c1 p.1.1
--                      let t2 := Core.Term.cast t#0 c2 p.2.1
--                      let t := openm! x τs #() #(t1, t2).to
--                      match h : t.infer_type G Δ Γ with -- Cheating?
--                      | none => none
--                      | some τ_inf =>
--                        if e : τ_inf == τ1' ~[K]~ τ2' then
--                          return (t, τ1' ~[K]~ τ2')
--                        else none

--                      -- return (t, τ1' ~[K]~ τ2')
--                   else none
--                  | _, _ => none)
--            return acc ++ candidates
--         else acc
--       | _ => acc

--       )


--     Except.ok ("ok" ++ Std.Format.line
--                -- ++ candidates.repr max_prec
--                ++ fcs.repr max_prec ++ Std.Format.line
--                )
--   | none => .error "BS"

 /-
[(fdF •Int, `0, Bool••
  {#((#0▸(((((((Λ[★ -:> ★] (Λ[★ -:> ★] (Λ[★] (Λ[★] (λ[`3 ~[★ -:> ★]~ `2] (λ[`1 ~[★]~ `0] (((refl! (`3 • `1))▸#0)▸#1))))))) •[F • Int]) •[F • Int]) •[`0]) •[`0]) • (((((((Λ[★ -:> ★ -:> ★] (Λ[★ -:> ★ -:> ★] (Λ[★] (Λ[★] (λ[`3 ~[★ -:> ★ -:> ★]~ `2] (λ[`1 ~[★]~ `0] (((refl! (`3 • `1))▸#0)▸#1))))))) •[F]) •[F]) •[Int]) •[Int]) • (refl! F)) • (refl! Int))) • (refl! `0)))
  , (FIB •Bool, Int••{#((refl! Int), (refl! Bool))}▸(((((((Λ[★ -:> ★] (Λ[★ -:> ★] (Λ[★] (Λ[★] (λ[`3 ~[★ -:> ★]~ `2] (λ[`1 ~[★]~ `0] (((refl! (`3 • `1))▸#0)▸#1))))))) •[F • Int]) •[F • Int]) •[Bool]) •[Bool]) • (((((((Λ[★ -:> ★ -:> ★] (Λ[★ -:> ★ -:> ★] (Λ[★] (Λ[★] (λ[`3 ~[★ -:> ★ -:> ★]~ `2] (λ[`1 ~[★]~ `0] (((refl! (`3 • `1))▸#0)▸#1))))))) •[F]) •[F]) •[Int]) •[Int]) • (refl! F)) • (refl! Int))) • (refl! Bool))))},
  `0 ~[★]~ Bool)]
-/


end Surface.Examples.TypeFunction
