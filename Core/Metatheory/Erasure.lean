import Core.Metatheory.Erasure.Lemmas

namespace Core

-- Top to bottom: JUST question mark
-- Bottom to top should be star. Might be arbitrarily any steps at the top
-- TODO: explore bisimulations
theorem erasure_sim (wf : ⊢ G) :
  G ⊢ t1 ~> t2 → ‖G‖  ⊢ ‖t1‖  ~>? ‖t2‖ 
-- TODO: determine why this broke!
| .beta (b := b) (t := t) => by
    rw[Erasure.erase]
    rw[erasure_sub_tm_su b]
    exact .step .beta
| @Red.betat G t A b => by
  rw [erasure_subst_ty_su b t]
  simp
  exact .step .betat
| .cast => .refl
| .prj_fst_app | .prj_snd_app => .refl
| .prj_fst_arr | .prj_snd_arr => .refl
| .allc | .apptc => .refl
| @Red.defn G x A t hdf => .step (.defn (GlobalEnv.erasure_ty wf hdf))
| .ctor1_congr (v := .appt _) (t := t) (t' := t') s
| .app_congr (f := t) (f' := t') s => by
  simp[Erasure.erase, Term.erase]
  generalize h1 : ‖t‖  = et
  generalize h2 : ‖t'‖  = et'
  have ih := erasure_sim wf s
  rw[h1, h2] at ih
  simp at h1
  simp at h2
  rw[h1, h2]
  rcases ih with _ | hr
  · exact .refl
  · exact .step (.app_congr hr)
| .ctor1_congr (v := .prj _) s => by apply erasure_sim wf s
| .apptc_congr1 _ | .apptc_congr2 _ | .cast_congr _ => .refl
| .allc_congr s => .refl 

| .data_match hd hp hs => by
  simp
  have hd' := erasure_data_prop hd
  have hp' := erasure_pattern_match hp
  have hs' := erasure_data_subst hs 
  exact .step (.data_match hd' hp' hs')
-- | openm_match {i : Nat} {ss : Fun.Vec Term m} :
--   Term.IsData .opn ss.to ctors ->
--   G[i]? = some (.inst x p b) ->
--   Pattern.Match ctors p ->
--   b' = b[Constructor.subst_type ctors ++ Ts2.list.reverse.map su ++ Ts1.list.reverse.map su ++ Subst.id Ty][Constructor.subst ctors ++ Subst.id Term] ->
--   Red G (openm! x Ts1 Ts2 ss) b'

| .openm_match hd hg hp hs => by
  have hd' := erasure_data_prop hd
  have hg' := GlobalEnv.erasure_some_inst hg
  have hp' := erasure_pattern_match hp
  have hs' := erasure_openm_subst hs
  -- exact .step (.data_match hd' hp' hs')
  repeat sorry
  -- exact .step (.openm_match hd' hg' hp' hs')
-- Both congruence cases are quite similar
| @Red.match_congr G m ss' n ps bs ss i st a => by
  simp[Erasure.erase, Term.erase]
  generalize hss : ‖ss i‖  = x
  generalize hss' : ‖ss' i‖ = x'
  let e := erasure_sim wf st
  rw[hss', hss] at e
  simp at hss
  simp at hss'
  cases e
  case _ =>
    have hfs : (fun n => ‖ss n‖) =  (fun n => ‖ss' n‖) := by simp; grind only
    simp at hfs
    simp[hfs]
    .exact .refl
  case _ st =>
    rw[←hss', ←hss] at st
    exact .step (Untyped.Red.match_congr i st (erasure_match_cong a))
| @Red.openm_congr G m ctors x p b b' Ts1 Ts2 i st h =>  by
  simp[Erasure.erase, Term.erase]
  let e := erasure_sim wf st
  generalize z1def : ‖Ts2 i‖ = z1
  generalize z2def : ‖ctors i‖  = z2
  rw[z1def, z2def] at e
  simp at z1def
  simp at z2def
  cases e
  case _ =>
    have hf : (fun n => ‖Ts2 n‖) = (fun n => ‖ctors n‖ ) := by simp; grind only
    simp at hf
    simp[hf]
    .exact .refl
  case _ h2 =>
    -- exact .step (Untyped.Red.openm_congr i h2)
    sorry

