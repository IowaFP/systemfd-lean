import Translation.Global
import Surface.Global
import Core.Global
import Surface.Typing
import Intermediate.Typing
import Core.Typing

import Core.Metatheory.Global
import Translation.Term.Lemmas

import Translation.Global.Lemmas.SI

import Lilac
open Lilac

namespace Core

theorem lookup_some_weaken_append {G' G : GlobalEnv} (wf : ⊢ (G' ++ G)) :
  lookup x G = some K -> lookup x G' = none
:= by
  intro h
  induction G' <;> simp at *
  case nil => simp [lookup]
  case cons hd tl ih =>
    cases hd
    case data D _ ctors =>
      cases wf; case _ wftl wfhd =>
      cases wfhd; case _ h1 h2 h3 =>
      simp [lookup_append_none] at h1; rcases h1 with ⟨h1a, h1b⟩
      simp [lookup]
      split
      · subst x; replace ih := ih wftl;
        simp [h1b] at h
      · simp [Vec.foldr_or_val_eq_none];
        apply And.intro; apply ih wftl;
        intro v v_in_vs; replace v_in_vs := Vec.getElem_of_mem v_in_vs
        rcases v_in_vs with ⟨i, v_in_vs⟩; simp at v_in_vs
        split at v_in_vs
        subst v; replace h3 := h3 i ctors[i].1 ctors[i].2 rfl;
        rcases h3 with ⟨e1, e2, e3⟩; replace ih := ih wftl; subst x;
        simp [Core.lookup_append_none] at e3;
        simp [h] at e3
        symm; apply v_in_vs
    case odata =>
      simp [Core.lookup]; split
      · subst x; cases wf; case _ wf wfhd =>
        simp; cases wfhd; case _ wfhd =>
        replace ih := ih wf; simp [Core.lookup_append_none] at wfhd; simp [h] at wfhd
      · cases wf; case _ wf _ => apply ih wf
    case defn =>
      cases wf; case _ wf wfhd =>
      cases wfhd; case _ wfhd _ _ =>
      simp [Core.lookup]; split
      simp [Core.lookup_append_none] at wfhd; subst x; simp [h] at wfhd
      apply ih wf
    case openm =>
      cases wf; case _ wf wfhd =>
      cases wfhd; case _ wfhd _ =>
      simp [Core.lookup]; split
      simp [Core.lookup_append_none] at wfhd; subst x; simp [h] at wfhd
      apply ih wf
    case inst =>
      cases wf; case _ wf wfhd =>
      cases wfhd; case _ wfhd _ =>
      apply ih wf
    case octor =>
      cases wf; case _ wftl wfhd =>
      cases wfhd; case _ h1 h2 =>
      simp [lookup_append_none] at h1; rcases h1 with ⟨h1a, h1b⟩
      simp [lookup]
      split
      subst x; simp [h1b] at h
      apply ih wftl

theorem lookup_kind_weaken_list {G' G : GlobalEnv} (wf : ⊢ (G' ++ G))
  : lookup_kind G x = some K -> lookup_kind (G' ++ G) x = some K
:= by
  intro h
  unfold lookup_kind at h;
  unfold lookup_kind;
  generalize zdef : lookup x G = z at *
  cases z <;> simp at h
  case _ z =>
  have lem : lookup x G' = none := lookup_some_weaken_append wf zdef
  have lem_lk := Core.lookup_append_weaken_left lem zdef
  simp [lem_lk]; apply h

theorem Kinding.weaken_global_list {G' G : GlobalEnv} (wf : ⊢ (G' ++ G)) : G&Δ ⊢ A : K -> (G' ++ G)&Δ ⊢ A : K
| var h => var h
| global h => global $ lookup_kind_weaken_list wf h
| arrow j1 j2 => arrow (j1.weaken_global_list wf) (j2.weaken_global_list wf)
| all j1 => all (j1.weaken_global_list wf)
| app j1 j2 => app (j1.weaken_global_list wf) (j2.weaken_global_list wf)
| eq j1 j2 => eq (j1.weaken_global_list wf) (j2.weaken_global_list wf)

theorem Ty.data?_global_weaken_list {G1 G : GlobalEnv} (wf : ⊢ (G1 ++ G))
  : Ty.data? c G A -> Ty.data? c (G1 ++ G) A
:= by
  intro h
  induction G1
  simp; apply h
  case _ hd tl ih =>
    have wf' := wf
    cases wf'; case _ wf' _ =>
    replace ih := ih wf'
    apply Ty.data?_global_weaken wf ih

end Core

namespace Translation.IC

def EnvHasLoop (G : Core.GlobalEnv) : Prop :=
  Core.lookup "loop" G = some (Core.Entry.openm "loop" ⟨1, (#(★), ⟨0, (#(), ⟨0, (#(), t#0)⟩)⟩)⟩)
  ∧ ∃ (i : Nat), G[i]? = some (Core.Global.inst "loop" #() (openm! "loop" #(t#0) #() #().to))

theorem EnvHasLoop.weaken {g : Core.Global}{G : Core.GlobalEnv} (wf : ⊢ (g :: G)) :
  EnvHasLoop G -> EnvHasLoop (g :: G)
:= by
  intro h
  cases wf; case _ wf wfhd =>
  cases wfhd <;> simp [EnvHasLoop]
  case data x _ ctors _ c _ =>
    simp [EnvHasLoop] at h; rcases h with ⟨h1, i, h2⟩
    simp [Core.lookup]
    split
    · subst x; grind
    · have e : (x = "loop") = False := by grind
      simp [Vec.foldr_or_val_some]; apply And.intro
      · apply And.intro;
        · apply h1
        · intro i h; replace c := c i ctors[i].1 ctors[i].2 rfl; rw[<-h] at c; simp [c.2.2] at h1
      exists i + 1
  case inst =>
    simp [EnvHasLoop] at h; rcases h with ⟨h1, i, h2⟩
    simp [Core.lookup]
    apply And.intro;
    apply h1
    exists i + 1
  all_goals try (
  case _ =>
    simp [EnvHasLoop] at h; rcases h with ⟨h1, i, h2⟩
    simp [Core.lookup]
    split
    · grind
    · apply And.intro;
      apply h1
      exists i + 1)

theorem EnvHasLoop.weaken_append {G1 G2 : Core.GlobalEnv} (wf : ⊢ (G1 ++ G2)) :
  EnvHasLoop G2 -> EnvHasLoop (G1 ++ G2)
:= by
  intro h
  induction G1 generalizing G2
  case nil => simp; apply h
  case cons hd tl ih =>
  have wf' := wf
  cases wf; case _ wftl wf =>
  replace ih := ih wftl h
  apply EnvHasLoop.weaken wf' ih

theorem mk_inst_mths_IC_length {Γ : Core.GlobalEnv} :
  mk_inst_mths_IC Γ mτs mths = .ok insts ->
  mths.length = insts.length
:= by
  intro h
  fun_induction mk_inst_mths_IC generalizing insts <;> simp at *
  cases h; simp
  case _ ih e1 e =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨insts', h1, h2⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨i, h2, h3⟩; rcases e with ⟨e1, e2, e3⟩; subst e1; subst e2
    subst h3; simp; apply ih h1


theorem mk_inst_mth_IC_shape :
  mk_inst_mth_IC Γ' τ mn m p t = Except.ok i ->
  ∃ b, i = .inst mn p b
:= by
  intro h
  unfold mk_inst_mth_IC at h
  split at h <;> simp at *
  split at h <;> simp [bind] at *
  case _ e =>
    subst e
    simp [Except.bind_eq_ok_iff] at h; rcases h with ⟨Δ, Γ, h⟩
    simp [Functor.map, Except.map] at h; rcases h with ⟨_, h⟩
    repeat (split at h <;> simp [Option.toTM] at *)
    case _ v _ => symm at h; exists v

theorem mk_inst_sc_IC_shape :
  mk_inst_sc_IC Γ' mn m p = Except.ok i ->
  ∃ b, i = .inst mn p b
:= by
  intro h
  unfold mk_inst_sc_IC at h
  split at h <;> simp at h
  simp [bind] at h
  split at h <;> try simp at h
  simp [Except.bind_eq_ok_iff, Option.toTM_some_eq_ok_iff] at h
  rcases h with ⟨ζ, Γ, h, h1⟩
  simp [Functor.map, Except.map_eq_ok_iff] at h1
  rcases h1 with ⟨j, h1, j2⟩
  exists j.fst; symm; apply j2

theorem mk_inst_fd_IC_shape :
  mk_inst_fd_IC Γ' mn m p = Except.ok i ->
  ∃ b, i = .inst mn p b
:= by
  intro h
  unfold mk_inst_fd_IC at h
  split at h <;> simp at h
  case _ R _ =>
  simp [bind] at h
  split at h <;> try simp at h
  simp [Except.bind_eq_ok_iff, Option.toTM_some_eq_ok_iff] at h
  rcases h with ⟨ζ, Γ, h, h1⟩
  split at h1 <;> try simp at h1
  · simp [Except.bind_eq_ok_iff] at h1
    rcases h1 with ⟨h1, h2⟩
    cases h2
    exists (openm! "loop" #(R⟨LeanSubst.Ren.add Core.Ty ζ.length⟩) #() Fun.Vec.nil)
  · cases h1;
    case _ t' _ =>
    exists t'.1


theorem mk_inst_mth_IC_wf {G : Core.GlobalEnv} (wf : ⊢ G) :
  mk_inst_mth_IC G ⟨m1, Ks1, m2, Ks2, n, Ts, R⟩ mn n p t = Except.ok i ->
  (Ks1.list ++ Ks2.list).reverse = Δ ->
  ∃ b, i = .inst mn p b ∧
  ∃ ζ Γ, Core.PatternBinders .opn G Δ n Ts p ζ Γ ∧ G&(ζ ++ Δ),Γ ⊢ b : R⟨.add Core.Ty ζ.length⟩
:= by
  intro h e
  unfold mk_inst_mth_IC at h
  split at h <;> simp at *
  split at h <;> simp [bind] at *
  case _ e1 e2 =>
  subst e2; rcases e1 with ⟨e1, e2⟩; subst e1;
  simp at e2; rcases e2 with ⟨e1, e2⟩; subst e1
  rcases e2 with ⟨e1, e2⟩; subst e1
  simp at e2; rcases e2 with ⟨e1, e2⟩; subst e1
  rcases e2 with ⟨e1, e2⟩; subst e1; subst e2
  simp [Except.bind_eq_ok_iff] at h; rcases h with ⟨ζ, Γ, h1, h2⟩
  simp [Option.toTM_some_eq_ok_iff] at h1
  simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨b, h2, h3⟩
  subst h3
  replace h1 := Core.pattern_binders_sound h1
  replace h2 := type_directed_translation_soundness wf h2
  exists b; simp; exists ζ; exists Γ; subst e; apply And.intro
  apply h1
  apply h2


theorem mk_inst_sc_IC_wf {G : Core.GlobalEnv} (wf : ⊢ G):
  mk_inst_sc_IC G mn n p = Except.ok i ->
  ⊢ (i :: G)
:= by
  intro h
  unfold mk_inst_sc_IC at h
  split at h <;> try simp at h
  case _ mn _ Ks1 _ Ks2 _ Ts _ h3 =>
  have e := Core.lookup_name_agrees h3; simp [Core.Entry.name] at e; subst e
  split at h <;> try simp at h
  case _ e =>
  subst e
  simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨ζ', Γ', h, h4⟩
  simp [Option.toTM_some_eq_ok_iff] at h
  simp [Functor.map, Except.map_eq_ok_iff] at h4; rcases h4 with ⟨⟨t, j⟩, h4, h5⟩
  subst h5; simp at *
  apply Core.ListGlobalWf.cons
  · apply Core.GlobalWf.inst (Δ := (Ks1.list ++ Ks2.list).reverse)
    apply h3
    rfl
    simp; apply Core.pattern_binders_sound h
    apply j
  · apply wf


theorem mk_inst_fd_IC_wf {G : Core.GlobalEnv} (lp : EnvHasLoop G) (wf : ⊢ G) :
  mk_inst_fd_IC G mn n p = Except.ok i ->
  ⊢ (i :: G)
:= by
  intro h
  unfold mk_inst_fd_IC at h
  split at h <;> try simp at h
  case _ mn _ Ks1 _ Ks2 _ Ts R h3 =>
  have e := Core.lookup_name_agrees h3; simp [Core.Entry.name] at e; subst e
  split at h <;> try simp at h
  case _ e =>
  rcases e with ⟨e1, e2⟩; subst e1
  simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨ζ', Γ', h, h4⟩
  simp [Option.toTM_some_eq_ok_iff] at h
  split at h4 <;> try simp at h4
  case _ =>
    simp [Except.bind_eq_ok_iff] at h4; rcases h4 with ⟨h4, h5⟩
    cases h5
    simp [Option.toTM_some_eq_ok_iff] at h4
    apply Core.ListGlobalWf.cons
    · apply Core.GlobalWf.inst  (Δ := (Ks1.list ++ Ks2.list).reverse)
      apply h3
      rfl
      simp; apply Core.pattern_binders_sound h
      apply Core.Typing.spctor (Ks1 := #(★)) (Ks2 := #()) (Ts := #()) (R := t#0);
      · simp [EnvHasLoop] at lp; simp [Core.lookup_spine_type, lp.1, Core.Entry.spine_type]
      · rfl
      · simp;
      · simp; apply Core.infer_kind_sound h4
      · simp
      · simp
      · simp
      · simp
      · simp
    · apply wf
  case _ j _ =>
    cases h4
    apply Core.ListGlobalWf.cons
    · apply Core.GlobalWf.inst (Δ := (Ks1.list ++ Ks2.list).reverse)
      apply h3
      rfl
      simp; apply Core.pattern_binders_sound h
      apply j.2
    · apply wf


theorem mk_inst_mths_IC_lookup_none {Γ : Core.GlobalEnv} (x : String) :
  mk_inst_mths_IC Γ mτs mths = Except.ok mths' ->
  Core.lookup x mths' = none
:= by
  intro h;
  fun_induction mk_inst_mths_IC generalizing mths' <;> simp at h
  · cases h; simp [Core.lookup]
  · case _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h2⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨G, h2, h3⟩
    replace h2 := mk_inst_mth_IC_shape h2
    rcases h2 with ⟨b, h2⟩; subst h2; cases h3;
    simp [Core.lookup]; apply ih; apply h1



theorem mk_inst_scs_IC_lookup_none {Γ : Core.GlobalEnv} {x : String} :
  mk_inst_scs_IC Γ scs_τs scs = Except.ok scs' ->
  Core.lookup x scs' = none
:= by
  intro h;
  fun_induction mk_inst_scs_IC generalizing scs' <;> simp at h
  · cases h; simp [Core.lookup]
  · case _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h2⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨G, h2, h3⟩
    replace h2 := mk_inst_sc_IC_shape h2
    rcases h2 with ⟨b, h2⟩; subst h2; cases h3;
    simp [Core.lookup]; apply ih; apply h1


theorem mk_inst_fds_IC_lookup_none {Γ : Core.GlobalEnv} (x : String) :
  mk_inst_fds_IC Γ scs = Except.ok scs' ->
  Core.lookup x scs' = none
:= by
  intro h;
  fun_induction mk_inst_fds_IC generalizing scs' <;> simp at h
  · cases h; simp [Core.lookup]
  · case _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h2⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨G, h2, h3⟩
    replace h2 := mk_inst_fd_IC_shape h2
    rcases h2 with ⟨b, h2⟩; subst h2; cases h3;
    simp [Core.lookup]; apply ih; apply h1


theorem lookup_translate_openmn_no_octor {τs : List (String × Core.SpineTy)} :
  Core.lookup x (List.map (fun x => Core.Global.openm x.1 x.2) τs) = some (Core.Entry.octor y R) -> False
:= by
  intro h
  induction τs <;> simp [Core.lookup] at *
  split at h <;> try simp at h
  case _ ih _ => apply ih h


theorem lookup_translate_fd_openmn_no_octor {n : Nat} {τs : List (String × List (Fin n) × Fin n × Core.SpineTy)} :
  Core.lookup x (List.map (fun x => Core.Global.openm x.1 x.2.2.2) τs) = some (Core.Entry.octor y R) -> False
:= by
  intro h
  induction τs <;> simp [Core.lookup] at *
  split at h <;> try simp at h
  case _ ih _ => apply ih h

theorem findIdx?_none_iff_lookup_name_none {mths : List (String × Core.SpineTy)} :
  List.findIdx? (fun y => x == y.fst) mths = none <->  Core.lookup x (List.map (fun x => Core.Global.openm x.fst x.snd) mths) = none
:= by
  induction mths <;> simp [Core.lookup]
  case _ hd tl ih =>
  apply Iff.intro
  · intro h
    have e : (x = hd.fst) = False := by grind
    simp [e]; simp [<-ih]; apply h.2
  · intro h;
    split at h
    cases h
    simp [<-ih] at h; apply And.intro; assumption; apply h

theorem findIdx?_some_iff_lookup_name_some {mths : List (String × Core.SpineTy)} :
  List.findIdx? (fun y => x == y.fst) mths = some i <->  (∃ j, ∃ (hj : j < mths.length), Core.lookup x (List.map (fun x => Core.Global.openm x.fst x.snd) mths) = Core.Entry.openm x mths[j].2 ∧ i = j)
:= by
  induction mths generalizing i <;> simp [Core.lookup]
  case _ hd tl ih =>
  apply Iff.intro
  · intro h
    simp [List.findIdx?_cons]at h;
    split at h;
    case _ =>
      have e : (x = hd.fst) = True := by grind
      cases h; simp [e]; symm; assumption
    case _ =>
      have e : (x = hd.fst) = False := by grind
      simp [e]; simp at h; rcases h with ⟨j, h1, h2⟩;
      subst i;
      replace ih := @ih j; replace ih := ih.mp h1; rcases ih with ⟨j, hj, ih⟩
      rcases ih with ⟨ih, e⟩; subst e
      simp; rw[ih]; simp; apply hj
  · intro h;
    split at h
    cases h
    sorry --
    sorry
    -- simp [<-ih] at h; apply And.intro; assumption; apply h


theorem findIdx?_some_iff_lookup_fd_name_some {mths : List (String × List (Fin n) × (Fin n) × Core.SpineTy)} : -- mth names are unique
  List.findIdx? (fun y => x == y.fst) mths = some i <->  (∃ j, ∃ (hj : j < mths.length), Core.lookup x (List.map (fun x => Core.Global.openm x.fst x.2.2.2) mths) = Core.Entry.openm x mths[j].2.2.2 ∧ i = j)
:= by
  induction mths generalizing i <;> simp [Core.lookup]
  case _ hd tl ih =>
  apply Iff.intro
  · intro h
    simp [List.findIdx?_cons]at h;
    split at h;
    case _ =>
      have e : (x = hd.fst) = True := by grind
      cases h; simp [e]; symm; assumption
    case _ =>
      have e : (x = hd.fst) = False := by grind
      simp [e]; simp at h; rcases h with ⟨j, h1, h2⟩;
      subst i;
      replace ih := @ih j; replace ih := ih.mp h1; rcases ih with ⟨j, hj, ih⟩
      rcases ih with ⟨ih, e⟩; subst e
      simp; rw[ih]; simp; apply hj
  · intro h;
    split at h
    cases h
    case _ h =>
      simp at h;
      have e : (x = hd.fst) = True := by grind
      sorry --
    · have e : (x = hd.fst) = False := by grind
      simp [List.findIdx?_cons, e]; replace ih := @ih i;
      rw [ih.2]; sorry
      exists i; simp;
      cases i;
      case zero => simp at h; sorry
      sorry
    -- simp [<-ih] at h; apply And.intro; assumption; apply h



theorem findIdx?_none_iff_lookup_fd_name_none {n : Nat} {mths : List (String × List (Fin n) × Fin n × Core.SpineTy)}
: List.findIdx? (fun y => x == y.fst) mths = none <->  Core.lookup x (List.map (fun x => Core.Global.openm x.1 x.2.2.2) mths) = none
:= by
  induction mths <;> simp [Core.lookup]
  case _ hd tl ih =>
  apply Iff.intro
  · intro h
    have e : (x = hd.fst) = False := by grind
    simp [e]; simp [<-ih]; apply h.2
  · intro h;
    split at h
    cases h
    simp [<-ih] at h; apply And.intro; assumption; apply h


theorem translate_IC_lookup_some_octor {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G'):
  ⟦ G ⟧ = .ok G' ->
  Core.lookup x G' = Core.Entry.octor y R ->
  Intermediate.lookup x G = Intermediate.Entry.octor y R
:= by
  intro h1 h2
  fun_induction translate_IC generalizing G' <;> simp at *
  case _ => -- nil
    simp [pure, Except.pure] at h1; subst G'; simp [Core.lookup] at h2
  case _ s _ _ ctors  _ ih => -- data
    simp [Functor.map, Except.map] at h1;
    split at h1 <;> simp at *
    subst G'
    simp [Core.lookup] at h2;
    split at h2 <;> try simp at *
    replace h2 := Vec.foldr_or h2; cases h2
    case _ h1 _ h2 =>
      cases wf; case _ wftl wfhd =>
      have e : (x = s) = False := by grind
      simp [Intermediate.lookup, e]
      simp at h2
    case _ h =>
      rcases h with ⟨hi, h4⟩;
      have e : (x = s) = False := by grind
      simp [Intermediate.lookup, e, Vec.foldr_or_val_some]
      cases wf; case _ wf _ =>
      apply And.intro
      have e := Core.lookup_name_agrees h4; simp [Core.Entry.name] at e; subst e;
      apply ih wf; assumption; apply h4
      intro i h5;
      generalize zdef : Vec.map (fun x_1 => if x = x_1.1.fst then some (Core.Entry.ctor x_1.1.fst x_1.snd x_1.1.snd) else none)
          ctors.zipIdx = z at *
      have lem : z[i] = z[i] := rfl
      conv at lem =>
        lhs
        rw[<-zdef]
      simp [h5] at lem; replace hi := hi z[i] Vec.getElem_mem; rw[<-lem] at hi; simp at hi

  case _ s _ _ _ ih => -- defn
    simp [bind, Except.bind] at h1;
    split at h1 <;> simp at *
    case _ h3 =>
    simp [Functor.map, Except.map] at h1
    split at h1 <;> try simp at h1
    subst G'; case _ h1 =>
    simp [Core.lookup] at h2
    split at h2 <;> try simp at h2
    cases wf; case _ wftl _ =>
    have e : (x = s) = False := by grind
    simp [Intermediate.lookup, e]
    apply ih wftl h3 h2

  case _ s _ _ fds scs mths _ ih =>   -- class decl
    simp [Functor.map, Except.map] at h1
    split at h1 <;> try simp at h1
    subst G'; case _ Γ' h1 =>
    simp [Intermediate.lookup]
    replace h2 := Core.lookup_append_some wf h2
    cases h2
    case _ h2 =>
      split
      · subst s; exfalso; apply lookup_translate_openmn_no_octor h2
      · exfalso; apply lookup_translate_openmn_no_octor h2
    case _ h2 =>
      rcases h2 with ⟨h3, h2⟩
      let wf' := Core.GlobalWf.drop_wf mths.length wf; simp at wf'
      replace h2 := Core.lookup_append_some wf' h2
      split
      case _ =>
        subst x;
        cases h2
        case _ h2 =>
          exfalso;
          have e := Core.lookup_name_agrees h2; simp [Core.Entry.name] at e; subst e;
          apply lookup_translate_openmn_no_octor h2
        case _ h2 =>
          rcases h2 with ⟨h2, h4⟩
          let wf' := Core.GlobalWf.drop_wf scs.length wf'; simp at wf'
          replace h4 := Core.lookup_append_some wf' h4
          cases h4
          case _ h4 =>
            exfalso;
            have e := Core.lookup_name_agrees h4; simp [Core.Entry.name] at e; subst e;
            apply lookup_translate_fd_openmn_no_octor h4
          case _ h4 =>
            rcases h4 with ⟨h3, h4⟩
            simp [Core.lookup] at h4
      case _ =>
        cases h2
        case _ h2 => exfalso; apply lookup_translate_openmn_no_octor h2
        case _ h2 =>
          rcases h2 with ⟨h6, h2⟩
          let wf' := Core.GlobalWf.drop_wf scs.length wf'; simp at wf'
          replace h4 := Core.lookup_append_some wf' h2
          cases h4
          case _ h4 =>
            exfalso; apply lookup_translate_fd_openmn_no_octor h4
          case _ h4 =>
            rcases h4 with ⟨h7, h4⟩
            have e : (x = s) = False := by grind
            simp [Core.lookup, e] at h4
            have e := Core.lookup_name_agrees h4; simp [Core.Entry.name] at e; subst e;
            split
            case _ =>
              split
              case _ =>
                replace h7 := findIdx?_none_iff_lookup_fd_name_none.2 h7; simp [h7]
                replace h2 := Core.lookup_append_some wf' h2
                cases h2
                case _ h2 => exfalso; apply lookup_translate_fd_openmn_no_octor h2
                case _ h2 =>
                  rcases h2 with ⟨_, h2⟩
                  simp [Core.lookup, e] at h2
                  replace wf' := Core.GlobalWf.drop_wf fds.length wf'; simp at wf'
                  cases wf'; case _ wf' _ =>
                  apply ih wf' h1 h2
              case _ i h5 =>
                simp [List.findIdx?_eq_some_iff_getElem] at h5; rcases h5 with ⟨hi, h5, _⟩;
                replace h6 := findIdx?_none_iff_lookup_name_none.2 h6; simp at h6;
                replace h6 := h6 scs[i].1 scs[i].2; grind
            case _ i h5 =>
            simp [List.findIdx?_eq_some_iff_getElem] at h5; rcases h5 with ⟨hi, h5, h6⟩;
            replace h3 := findIdx?_none_iff_lookup_name_none.2 h3; simp at h3;
            replace h3 := h3 mths[i].1 mths[i].2; grind

  case _ iname cls_name _ _ _ _ _ _ fds scs mths _ ih => -- inst decl
    simp [bind, Except.bind] at h1;
    split at h1 <;> try simp at h1
    case _ h3 =>
    simp [Functor.map, Except.map] at h1
    split at h1 <;> try simp at h1
    case _ scs_τs mτs h4 =>
    split at h1 <;> try simp at h1
    case _ h5 =>
    subst h5
    split at h1 <;> try simp at h1
    case _ mths' h6 =>
    split at h1 <;> try simp at h1
    case _ scs' h7 =>
    split at h1 <;> try simp at h1
    case _ fds' h8 =>
    subst G'
    simp [Intermediate.lookup];
    split
    case _ e =>
      subst e
      have e := Core.lookup_name_agrees h2; simp [Core.Entry.name] at e; subst e;
      replace h2 := Core.lookup_append_some wf h2
      cases h2
      case _ h2 =>
        exfalso; have lem := mk_inst_fds_IC_lookup_none h8 (x := y); simp [lem] at h2
      case _ h =>
        rcases h with ⟨_, h2⟩
        replace wf := Core.GlobalWf.drop_wf (fds'.length) wf; simp at wf
        replace h2 := Core.lookup_append_some wf h2
        cases h2
        case _ h2 =>
          exfalso; have lem := mk_inst_scs_IC_lookup_none h7 (x := y); simp [lem] at h2
        case _ h2 =>
          rcases h2 with ⟨_, h2⟩
          replace wf := Core.GlobalWf.drop_wf (scs'.length) wf; simp at wf
          replace h2 := Core.lookup_append_some wf h2
          cases h2
          case _ h2 =>
             exfalso; have lem := mk_inst_mths_IC_lookup_none h6 (x := y); simp [lem] at h2
          case _ h2 => simp [Core.lookup] at h2; simp [h2]

    case _ =>
      have e : (x = iname) = False := by grind
      have e := Core.lookup_name_agrees h2; simp [Core.Entry.name] at e; subst e;
      replace h6 := mk_inst_mths_IC_lookup_none y h6
      replace h7 := mk_inst_scs_IC_lookup_none (x := y) h7
      replace h8 := mk_inst_fds_IC_lookup_none y h8;
      replace h2 := Core.lookup_append_some wf h2
      cases h2
      case _ h2 => exfalso; simp [h8] at h2
      case _ h2 =>
        rcases h2 with ⟨_, h2⟩
        replace wf := Core.GlobalWf.drop_wf (fds'.length) wf; simp at wf
        replace h2 := Core.lookup_append_some wf h2;
        cases h2
        case _ h2 => simp [h7] at h2
        case _ h2 =>
        replace wf := Core.GlobalWf.drop_wf (scs'.length) wf; simp at wf
        rcases h2 with ⟨_, h2⟩;
        replace h2 := Core.lookup_append_some wf h2;
        cases h2
        case _ h2 => simp [h6] at h2
        case _ h2 =>
        replace wf := Core.GlobalWf.drop_wf (mths'.length) wf; simp at wf
        rcases h2 with ⟨_, h2⟩
        simp [Core.lookup, e] at h2
        cases wf; case _ wf _ =>
        apply ih wf h3 h2


theorem translate_IC_query {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G'):
  ⟦ G ⟧ = Except.ok G' ->
  Core.Query G' Core.DataConst.opn q Ts ->
  Intermediate.Query G Core.DataConst.opn q Ts
:= by
  intro h1 h2
  simp at h1 h2
  induction h2
  case nil  => constructor
  case cons h _ ih =>
    constructor
    simp [Core.lookup_ctor?] at h;
    split at h;
    · simp [Option.getD_eq_iff] at h;
      rcases h with ⟨ent, lk, h⟩
      cases ent <;> simp [Core.Entry.ctor?] at h
      split at h;
      simp at h; subst h; case _ oc R _ _ _ e1 e2 =>
        simp [Intermediate.lookup_ctor?]; rw[e2]; simp; simp [Option.getD_eq_iff];
        exists Intermediate.Entry.octor oc R
        apply And.intro
        case _ => apply translate_IC_lookup_some_octor wf h1 lk
        simp [Intermediate.Entry.ctor?, e1]
      cases h
    · cases h
    apply ih


theorem mk_inst_mths_IC_indexing {j : Nat} :
  mk_inst_mths_IC Γ mτs ms = Except.ok mths' ->
  ms[j]? = .some ⟨x, nc, p, b⟩ ->
  ∃ b', mths'[j]? = .some (Core.Global.inst (m := nc) x p b')
:= by
 intro h1 h2
 fun_induction mk_inst_mths_IC generalizing mths' j <;> simp at *
 case _ ih e1 e =>
   simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨ms', h1, i⟩
   simp [Functor.map, Except.map] at i
   split at i <;> try simp at *
   case _ h =>
   subst mths'
   rcases e with ⟨e1, e2⟩; subst e1
   cases j <;> simp at *
   case zero h4 =>
     rcases h2 with ⟨e, h2, h3⟩; subst h2; simp at h3; rcases h3 with ⟨e1, e2⟩;
     subst e1; subst e2; subst e; apply mk_inst_mth_IC_shape h
   case succ n =>
   apply ih h1 h2

theorem mk_inst_fds_IC_indexing {j : Nat} :
  mk_inst_fds_IC Γ fds = Except.ok fds' ->
  fds[j]? = .some ⟨x, nc, p⟩ ->
  ∃ b', fds'[j]? = .some (Core.Global.inst (m := nc) x p b')
:= by
 intro h1 h2
 fun_induction mk_inst_fds_IC generalizing fds' j <;> simp at *
 case _ ih e =>
   simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨fd', h1, i⟩
   simp [Functor.map, Except.map] at i
   split at i <;> try simp at *
   case _ h =>
   subst fds'
   rcases e with ⟨e1, e2⟩; subst e1 e2
   cases j <;> simp at *
   case zero =>
     rcases h2 with ⟨e, h2, h3⟩; subst h2; simp at h3; rcases h3 with ⟨e1, e2⟩;
     subst e; apply mk_inst_fd_IC_shape h
   case succ n =>
     apply ih h1 h2

theorem mk_inst_scs_IC_indexing {j : Nat} :
  mk_inst_scs_IC Γ mτs ms = Except.ok scs' ->
  ms[j]? = .some ⟨x, nc, p⟩ ->
  ∃ b', scs'[j]? = .some (Core.Global.inst (m := nc) x p b')
:= by
 intro h1 h2
 fun_induction mk_inst_scs_IC generalizing scs' j <;> simp at *
 case _ ih e1 e =>
   simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨ms', h1, i⟩
   simp [Functor.map, Except.map] at i
   split at i <;> try simp at *
   case _ h =>
   subst scs'
   rcases e with ⟨⟨e1, e2⟩, e3⟩; subst e1 e2 e3
   cases j <;> simp at *
   case zero h4 =>
     rcases h2 with ⟨e, h2, h3⟩; subst h2; simp at h3; rcases h3 with ⟨e1, e2⟩;
     subst e; apply mk_inst_sc_IC_shape h
   case succ n =>
   apply ih h1 h2


theorem translate_IC_indexing_inst_fds {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} {i : Nat} (wf : ⊢ G) :
  ⟦ G ⟧ = .ok G' ->
  G[i]? = some (Intermediate.Global.instDecl ⟨n, cls_name, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths⟩) ->
  (∃ (j1 : Nat), ∃ p, fds[j1]? = some ⟨x, nc, p⟩ ∧ Core.Query.Match q p) ->
  ∃ (i2 : Nat), ∃ b p, G'[i2]? = some (Core.Global.inst x p b) ∧ Core.Query.Match q p
:= by
  intro h1 h2 h3
  fun_induction translate_IC generalizing G' i <;> simp at *
  case _ ih => -- data
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨G', h1, h2⟩
    subst h2
    rcases h3 with ⟨j1, p, h3, h4⟩
    cases i <;> simp at h2
    case _ i =>
    cases wf; case _ wftl _ =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨j, b, p, h1, h2⟩
    exists j + 1; exists b; exists p
  case _ ih =>  -- defn
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
    simp [Functor.map, Except.map] at h2;
    split at h2 <;> simp at *
    subst G'
    cases i <;> simp at h2
    case _ i =>
    cases wf; case _ wftl _ =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨i, b, p, ih1, ih2⟩
    exists i + 1; exists b; exists p
  case _ s _ K fds' scs' mths' _ ih => -- class
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
    subst G'
    cases wf; case _ wftl wfhd =>
    cases i <;> simp at *
    case _ i =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨i, b, p, ih1, ih2⟩;
    cases wfhd;
    case _ c1 c2 c3 c4 c5 c6 =>
    generalize fdsdef : List.map (fun x => Core.Global.openm x.fst x.2.2.2) fds' = fds''  at *
    generalize mthdef : List.map (fun x => Core.Global.openm x.fst x.snd) mths' = mths''  at *
    generalize scsdef : (List.map (fun x => Core.Global.openm x.fst x.snd) scs') = scs'' at *
    generalize zdef : Core.Global.odata s (Core.Kind.mk_cls_kind K) :: Γ' = Γ'' at *
    exists (mths''.length + (scs''.length + (fds''.length + (1 + i))))
    have lemi : i < Γ'.length := by simp [List.getElem?_eq_some_iff] at ih1; rcases ih1 with ⟨h, _⟩; apply h;
    have lem : mths''.length ≤ mths''.length + scs''.length + scs''.length + (1 + i) := by omega
    exists b; exists p;
    simp [List.getElem?_eq_some_iff];
    apply And.intro
    · simp [<-zdef]; constructor;
      · grind
      · omega
    · apply ih2
  case _ iname cls_name k1 k2 k3 Ks1 Ks2 tys _ _ _ _ ih => -- inst
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> try simp at h3
    case _ lki_cls =>
    split at h3 <;> try simp at h3
    case _ cls_name _ _ _ _ e =>
    subst e
    simp [Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨mthsΓ, h3, h4⟩
    rcases h4 with ⟨scsΓ, h4, h5⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h5; rcases h5 with ⟨fdsΓ, h5, h6⟩
    generalize Γdef : (Core.Global.octor iname ⟨k1, (Ks1, ⟨k2, (Ks2, ⟨k3, (tys, (gt#cls_name).mkApps_nats (List.map (fun x => x + k2) (List.range k1)).reverse)⟩)⟩)⟩ :: Γ') = Γ'' at *
    subst G'
    cases i <;> simp at *
    case _ =>
      rcases h2 with ⟨e1, e2, e3, e4, e5, e6⟩; subst e1 e2 e3 e4 e5;
      simp at e6; rcases e6 with ⟨e1, e2, e3, e4, e5, e6⟩;  subst e1 e2 e3 e4 e5 e6;
      rcases h3 with ⟨j, p, h6, h7⟩;
      have lem := mk_inst_fds_IC_indexing h5 h6; rcases lem with ⟨b, lem⟩
      exists j; exists b; exists p;
      simp [List.getElem?_eq_some_iff]
      simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨h, lem⟩
      apply And.intro
      constructor;
      · simp [List.getElem_append_left h]; apply lem
      · omega
      apply h7

    case _ i =>
      cases wf; case _ wftl _ =>
      have lem := ih wftl h1 h2
      rcases lem with ⟨j, b, p, ih1, ih2⟩
      exists (fdsΓ.length + (scsΓ.length + (mthsΓ.length + (1 + j)))); exists b; exists p
      apply And.intro
      · simp [<-Γdef, List.getElem?_append_right]; grind
      · apply ih2


theorem translate_IC_indexing_inst_scs {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} {i : Nat} (wf : ⊢ G) :
  ⟦ G ⟧ = .ok G' ->
  G[i]? = some (Intermediate.Global.instDecl ⟨n, cls_name, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths⟩) ->
  (∃ (j1 : Nat), ∃ p, scs[j1]? = some ⟨x, nc, p⟩ ∧ Core.Query.Match q p) ->
  ∃ (i2 : Nat), ∃ b p, G'[i2]? = some (Core.Global.inst x p b) ∧ Core.Query.Match q p
:= by
  intro h1 h2 h3
  fun_induction translate_IC generalizing G' i <;> simp at *
  case _ ih =>
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨G', h1, h2⟩
    subst h2
    rcases h3 with ⟨j1, p, h3, h4⟩
    cases i <;> simp at h2
    case _ i =>
    cases wf; case _ wftl _ =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨j, b, p, h1, h2⟩
    exists j + 1; exists b; exists p

  case _ ih => -- defn
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
    simp [Functor.map, Except.map] at h2;
    split at h2 <;> simp at *
    subst G'
    cases i <;> simp at h2
    case _ i =>
    cases wf; case _ wftl _ =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨i, b, p, ih1, ih2⟩
    exists i + 1; exists b; exists p

  case _ s _ K fds' scs' mths' _ ih => -- class
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
    subst G'
    cases wf; case _ wftl wfhd =>
    cases i <;> simp at *
    case _ i =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨i, b, p, ih1, ih2⟩;
    cases wfhd;
    case _ c1 c2 c3 c4 c5 c6 =>
    generalize fdsdef : List.map (fun x => Core.Global.openm x.fst x.2.2.2) fds' = fds''  at *
    generalize mthdef : List.map (fun x => Core.Global.openm x.fst x.snd) mths' = mths''  at *
    generalize scsdef : (List.map (fun x => Core.Global.openm x.fst x.snd) scs') = scs'' at *
    generalize zdef : Core.Global.odata s (Core.Kind.mk_cls_kind K) :: Γ' = Γ'' at *
    exists (mths''.length + (scs''.length + (fds''.length + (1 + i))))
    have lemi : i < Γ'.length := by simp [List.getElem?_eq_some_iff] at ih1; rcases ih1 with ⟨h, _⟩; apply h;
    have lem : mths''.length ≤ mths''.length + scs''.length + scs''.length + (1 + i) := by omega
    exists b; exists p;
    simp [List.getElem?_eq_some_iff];
    apply And.intro
    · simp [<-zdef]; constructor;  -- exists
      · grind
      · omega
    · apply ih2

  case _ iname cls_name k1 k2 k3 Ks1 Ks2 tys _ _ _ _ ih => -- inst
    simp [bind, Except.bind_eq_ok_iff] at h1
    rcases h1 with ⟨Γ', h1, h3⟩
    simp [Functor.map] at h3
    split at h3 <;> try simp at h3
    case _ lki_cls =>
    split at h3 <;> try simp at h3
    case _ cls_name _ _ _ _ e =>
    subst e
    simp [Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨mthsΓ, h3, h4⟩
    simp [Except.map_eq_ok_iff] at h4; rcases h4 with ⟨scsΓ, h4, h5⟩
    rcases h5 with ⟨fdsΓ, h5, h6⟩
    generalize Γdef : (Core.Global.octor iname ⟨k1, (Ks1, ⟨k2, (Ks2, ⟨k3, (tys, (gt#cls_name).mkApps_nats (List.map (fun x => x + k2) (List.range k1)).reverse)⟩)⟩)⟩ :: Γ') = Γ'' at *
    subst G'
    cases i
    case zero =>
      simp at h2; rcases h2 with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩;
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
      rcases h3 with ⟨j, p, h6, h7⟩;
      have lem := mk_inst_scs_IC_indexing h4 h6; rcases lem with ⟨b, lem⟩
      exists fdsΓ.length + j; exists b; exists p;
      simp [List.getElem?_eq_some_iff]
      simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨h, lem⟩
      apply And.intro
      constructor;
      · have lem_len := List.getElem_append_left (as := scsΓ) (bs := (mthsΓ ++ Γ'')) (i := j)
                         (h := h) (h' := by grind);
        simp [lem_len, lem]
      · grind
      apply h7
    case succ i =>
      simp at h2
      cases wf; case _ wftl _ =>
      have lem := ih wftl h1 h2
      rcases lem with ⟨j, b, p, ih1, ih2⟩
      exists (fdsΓ.length + (scsΓ.length + (mthsΓ.length + (1 + j)))); exists b; exists p
      apply And.intro
      · simp [<-Γdef, List.getElem?_append_right]; grind
      · apply ih2


theorem translate_IC_indexing_inst_mths {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} {i : Nat} (wf : ⊢ G) :
  ⟦ G ⟧ = .ok G' ->
  G[i]? = some (Intermediate.Global.instDecl ⟨n, cls_name, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths⟩) ->
  (∃ (j1 : Nat), ∃ b p, mths[j1]? = some ⟨x, nc, p, b⟩ ∧ Core.Query.Match q p) ->
  ∃ (i2 : Nat), ∃ b p, G'[i2]? = some (Core.Global.inst x p b) ∧ Core.Query.Match q p
:= by
  intro h1 h2 h3
  fun_induction translate_IC generalizing G' i <;> simp at *
  case _ ih =>
    simp [Functor.map, Except.map] at h1; split at h1 <;> simp at h1
    case _ h1 =>
    subst G'
    rcases h3 with ⟨j1, b, p, h3, h4⟩
    cases i <;> simp at h2
    case _ i =>
    cases wf; case _ wftl _ =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨j, b, p, h1, h2⟩
    exists j + 1; exists b; exists p

  case _ ih => -- defn
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
    simp [Functor.map, Except.map] at h2;
    split at h2 <;> simp at *
    subst G'
    cases i <;> simp at h2
    case _ i =>
    cases wf; case _ wftl _ =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨i, b, p, ih1, ih2⟩
    exists i + 1; exists b; exists p

  case _ s _ K fds' scs' mths' _ ih => -- class
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
    subst G'
    cases wf; case _ wftl wfhd =>
    cases i <;> simp at *
    case _ i =>
    replace ih := ih wftl h1 h2
    rcases ih with ⟨i, b, p, ih1, ih2⟩;
    cases wfhd;
    case _ c1 c2 c3 c4 c5 c6 =>
    generalize fdsdef : List.map (fun x => Core.Global.openm x.fst x.2.2.2) fds' = fds''  at *
    generalize mthdef : List.map (fun x => Core.Global.openm x.fst x.snd) mths' = mths''  at *
    generalize scsdef : (List.map (fun x => Core.Global.openm x.fst x.snd) scs') = scs'' at *
    generalize zdef : Core.Global.odata s (Core.Kind.mk_cls_kind K) :: Γ' = Γ'' at *
    exists (mths''.length + (scs''.length + (fds''.length + (1 + i))))
    have lemi : i < Γ'.length := by simp [List.getElem?_eq_some_iff] at ih1; rcases ih1 with ⟨h, _⟩; apply h;
    have lem : mths''.length ≤ mths''.length + scs''.length + scs''.length + (1 + i) := by omega
    exists b; exists p;
    simp [List.getElem?_eq_some_iff];
    apply And.intro
    · simp [<-zdef]; constructor;
      · grind
      · omega
    · apply ih2

  case _ iname cls_name k1 k2 k3 Ks1 Ks2 tys _ _ _ _ ih => -- inst
    simp [bind, Except.bind_eq_ok_iff] at h1
    rcases h1 with ⟨Γ', h1, h3⟩
    simp [Functor.map] at h3
    split at h3 <;> try simp at h3
    case _ lki_cls =>
    split at h3 <;> try simp at h3
    case _ cls_name _ _ _ _ e =>
    subst e
    simp [Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨mthsΓ, h3, h4⟩
    simp [Except.map_eq_ok_iff] at h4; rcases h4 with ⟨scsΓ, h4, h5⟩
    rcases h5 with ⟨fdsΓ, h5, h6⟩
    generalize Γdef : (Core.Global.octor iname ⟨k1, (Ks1, ⟨k2, (Ks2, ⟨k3, (tys, (gt#cls_name).mkApps_nats (List.map (fun x => x + k2) (List.range k1)).reverse)⟩)⟩)⟩ :: Γ') = Γ'' at *
    subst G'
    cases i
    case zero =>
      simp at h2; rcases h2 with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩;
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
      rcases h3 with ⟨j, t', p, h7, h8⟩;
      have lem := mk_inst_mths_IC_indexing h3 h7; rcases lem with ⟨b, lem⟩
      exists (fdsΓ.length + scsΓ.length + j); exists b; exists p;
      simp [List.getElem?_eq_some_iff]
      simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨h, lem⟩
      have lem_len_sub : fdsΓ.length + scsΓ.length + j - fdsΓ.length = scsΓ.length + j := by omega
      apply And.intro
      constructor;
      · have lem_len := List.getElem_append_right (as := fdsΓ) (bs := (scsΓ ++ mthsΓ ++ Γ''))
                         (i := fdsΓ.length + scsΓ.length + j) (by omega) (h₂ := by simp [<-Γdef]; omega)
        conv at lem_len =>
          rhs
          simp [lem_len_sub]
        simp at lem_len; simp [lem_len]
        simp [List.getElem_append_left (as := mthsΓ) (bs := Γ'') h, lem];
      · grind
      apply h8
    case succ i =>
      simp at h2
      cases wf; case _ wftl _ =>
      have lem := ih wftl h1 h2
      rcases lem with ⟨j, b, p, ih1, ih2⟩
      exists (fdsΓ.length + (scsΓ.length + (mthsΓ.length + (1 + j)))); exists b; exists p
      apply And.intro
      · simp [<-Γdef, List.getElem?_append_right]; grind
      · apply ih2


theorem lookup_name_match_implies_some_contra {mths : List (String × Core.SpineTy)} :
  Core.lookup x (List.map (fun x => Core.Global.openm x.fst x.snd) mths) = some (Core.Entry.openm x mτ) ->
  ∃ i, List.findIdx? (fun y => x == y.fst) mths = some i ∧ mths[i]? = some (x, mτ)
:= by
  intro h
  induction mths <;> try simp [Core.lookup] at h
  case _ hd tl ih =>
  split at h
  case _ e =>
    subst e; simp at h; subst mτ; exists 0; simp [List.findIdx?_eq_some_iff_getElem]
  case _ e =>
    have lem := ih h
    rcases lem with ⟨i, ih⟩
    exists i + 1; simp [List.findIdx?_eq_some_iff_getElem] at ih
    simp [List.findIdx?_eq_some_iff_getElem]
    grind

theorem lookup_fd_name_match_implies_some_contra {mths : List (String × List (Fin k) × Fin k × Core.SpineTy)} :
  Core.lookup x (List.map (fun x => Core.Global.openm x.1 x.2.2.2) mths) = some (Core.Entry.openm x mτ) ->
  ∃ i dms det, List.findIdx? (fun y => x == y.fst) mths = some i ∧ mths[i]? = some (x, dms, det, mτ)
:= by
  intro h
  induction mths <;> try simp [Core.lookup] at h
  case _ hd tl ih =>
  split at h
  case _ e =>
    subst e; simp at h; subst mτ; exists 0; exists hd.2.1; exists hd.2.2.1;
    simp [List.findIdx?_eq_some_iff_getElem];
  case _ e =>
    have lem := ih h
    rcases lem with ⟨i, ih⟩
    exists i + 1; simp [List.findIdx?_eq_some_iff_getElem] at ih
    simp [List.findIdx?_eq_some_iff_getElem]
    grind


theorem lookup_IC_data {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G)
  {K : Core.Kind} :
  ⟦ G ⟧ = .ok G' ->
  Intermediate.lookup x G = Intermediate.Entry.data x K ctors ->
  Core.lookup x G' = Core.Entry.data x K ctors
:= by
  intro h1 h2
  fun_induction translate_IC generalizing G' <;> simp [Intermediate.lookup] at *
  case _ s _ _ ctors _ ih =>
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩;
    subst G';
    split at h2
    · subst x; simp at h2; simp [Core.lookup]; apply h2
    · have e : (x = s) = False := by grind
      simp [Core.lookup, e]
      replace h2 := Vec.foldr_or h2
      cases h2
      case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
      case _ h2 =>
      cases wf; case _ wf _ =>
      have lem := ih wf h1 h2.2;
      rcases h2 with ⟨h2, h3⟩
      simp [Vec.foldr_or_val_some]
      apply And.intro
      · apply ih wf h1 h3
      · intro i h;
        generalize zdef : Vec.map (fun y => if x = y.1.fst then some (Intermediate.Entry.ctor y.1.fst y.snd y.1.snd) else none) ctors.zipIdx = z at *
        have lem : z[i] = z[i] := rfl
        conv at lem =>
          rhs
          rw[<-zdef]
        simp [h] at lem; replace h2 := h2 z[i] Vec.getElem_mem; simp [h2] at lem
  case _ s _ _ _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h1;
    rcases h1 with ⟨Γ', h1, h3⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h3; rcases h3 with ⟨_, h3, h4⟩; subst G'
    cases wf; case _ wf _ =>
    split at h2
    · subst x; simp at h2
    · have e : (x = s) = False := by grind
      simp [Core.lookup, e]; apply ih wf h1 h2
  case _ s _ _ _ _ mths _ ih => -- openm
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩;
    subst G'; split at h2
    · subst x; simp at h2
    · split at h2
      case _ h2 h3 =>
        split at h2
        case _ h4 =>
          split at h2 <;> try simp at h2
          case _ h5 =>
            apply Core.lookup_append_some_mpr
            apply Or.inr
            apply And.intro
            apply findIdx?_none_iff_lookup_name_none.1 h3
            apply Core.lookup_append_some_mpr
            apply Or.inr
            apply And.intro
            apply findIdx?_none_iff_lookup_name_none.1 h4
            have e : (x = s) = False := by grind
            apply Core.lookup_append_some_mpr;
            apply Or.inr;
            apply And.intro
            apply findIdx?_none_iff_lookup_fd_name_none.1 h5
            simp [Core.lookup, e];
            cases wf; case _ wf _ => apply ih wf h1 h2
          case _ h4 =>
            simp [List.findIdx?_eq_some_iff_getElem] at h4;
            rcases h4 with ⟨hi, h4, h5⟩
            simp [List.getElem?_eq_getElem (h := hi)] at h2
        case _ h4 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h4;
        rcases h4 with ⟨hi, h4, h5⟩
        simp [List.getElem?_eq_getElem (h := hi)] at h2
      case _ h3 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h4⟩
        simp [List.getElem?_eq_getElem hi] at h2
  case _ iname cls_name _ _ _ _ _ _ _ _  mths _ ih =>  -- inst
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h2 <;> try simp at h2
    split at h3 <;> try simp at h3
    case _ h4 =>
    split at h3 <;> try simp at h3
    case _ e =>
    subst e
    simp [Functor.map, Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨mths', h3, h5⟩
    simp [Except.map_eq_ok_iff] at h5; rcases h5 with ⟨scs', h5, h6⟩
    rcases h6 with ⟨fds', h6, h7⟩
    subst h7;
    cases wf; case _ wf wfhd =>
    apply Core.lookup_append_some_mpr
    apply Or.inr
    apply And.intro
    · clear wf wfhd ih h1
      apply mk_inst_fds_IC_lookup_none x h6
    · have e : (x = iname) = False := by grind
      apply Core.lookup_append_some_mpr
      apply Or.inr;
      apply And.intro
      apply mk_inst_scs_IC_lookup_none h5
      apply Core.lookup_append_some_mpr
      apply Or.inr
      simp [Core.lookup, e];
      apply And.intro
      · apply mk_inst_mths_IC_lookup_none x h3
      · apply ih wf h1 h2


theorem lookup_IC_odata {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv}{Ks : Vec Core.Kind kc}
  (wf : ⊢ G) :
  ⟦ G ⟧ = .ok G' ->
  Intermediate.lookup x G = Intermediate.Entry.odata x Ks fds scs mths ->
  Core.lookup x G' = Core.Entry.odata x (Core.Kind.mk_cls_kind Ks)
:= by
  intro h1 h2
  fun_induction translate_IC generalizing G' <;> simp [Intermediate.lookup] at *
  case _ s _ _ ctors _ ih =>
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩;
    subst G';
    split at h2
    · subst x; simp at h2;
    · have e : (x = s) = False := by grind
      simp [Core.lookup, e]
      replace h2 := Vec.foldr_or h2
      cases h2
      case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
      case _ h2 =>
      cases wf; case _ wf _ =>
      have lem := ih wf h1 h2.2;
      rcases h2 with ⟨h2, h3⟩
      simp [Vec.foldr_or_val_some]
      apply And.intro
      · apply ih wf h1 h3
      · intro i h;
        generalize zdef : Vec.map (fun y => if x = y.1.fst then some (Intermediate.Entry.ctor y.1.fst y.snd y.1.snd) else none) ctors.zipIdx = z at *
        have lem : z[i] = z[i] := rfl
        conv at lem =>
          rhs
          rw[<-zdef]
        simp [h] at lem; replace h2 := h2 z[i] Vec.getElem_mem; simp [h2] at lem
  case _ s _ _ _ ih =>
    cases wf; case _ wf _ =>
    simp [bind, Except.bind_eq_ok_iff] at h1;
    rcases h1 with ⟨Γ', h1, h3⟩
    simp [Functor.map, Except.map_eq_ok_iff] at h3; rcases h3 with ⟨_, h3, h4⟩; subst G'
    split at h2
    · subst x; simp at h2
    · have e : (x = s) = False := by grind
      simp [Core.lookup, e]; apply ih wf h1 h2

  case _ s kU _ _ _ mths _ ih => -- class
    cases wf; case _ wf wfhd =>
    simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩;
    subst G'; split at h2
    case _ e =>
      cases wfhd; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 =>
      subst e; cases h2
      apply Core.lookup_append_some_mpr; apply Or.inr
      apply And.intro
      · clear ih
        simp [<-findIdx?_none_iff_lookup_name_none];
        intro y τ m_in_mths;
        replace m_in_mths : ∃ i : Nat, mths[i]? = some (y, τ) := by apply List.getElem?_of_mem m_in_mths
        rcases m_in_mths with ⟨i, lem⟩; simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨hi, lem⟩;
        replace c10 := c10 i hi; simp [lem] at c10; intro; apply c10.1; symm; assumption
      · apply Core.lookup_append_some_mpr; apply Or.inr
        apply And.intro
        · simp [<-findIdx?_none_iff_lookup_name_none];
          intro y τ m_in_mths;
          replace m_in_mths : ∃ i : Nat, scs[i]? = some (y, τ) := by apply List.getElem?_of_mem m_in_mths
          rcases m_in_mths with ⟨i, lem⟩; simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨hi, lem⟩;
          replace c5 := c5 i hi; simp [lem] at c5; intro; apply c5.1; symm; assumption
        · apply Core.lookup_append_some_mpr; apply Or.inr
          apply And.intro
          · simp [<-findIdx?_none_iff_lookup_fd_name_none];
            intro y dms det τ m_in_mths;
            replace m_in_mths := List.getElem?_of_mem m_in_mths
            rcases m_in_mths with ⟨i, lem⟩; simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨hi, lem⟩;
            replace c2 := c2 i hi; simp [lem] at c2; intro; apply c2.1; symm; assumption
          · simp [Core.lookup]

    case _ =>
      split at h2
      case _ h2 h3 =>
        split at h2
        case _ h4 =>
          split at h2 <;> try simp at h2
          case _ h5 =>
            apply Core.lookup_append_some_mpr
            apply Or.inr;
            apply And.intro
            apply findIdx?_none_iff_lookup_name_none.1 h3
            apply Core.lookup_append_some_mpr
            apply Or.inr;
            apply And.intro
            apply findIdx?_none_iff_lookup_name_none.1 h4
            have e : (x = s) = False := by grind
            apply Core.lookup_append_some_mpr
            apply Or.inr
            apply And.intro
            apply findIdx?_none_iff_lookup_fd_name_none.1 h5
            simp [Core.lookup, e]; apply ih wf h1 h2
          case _ i h4 =>
            simp [List.findIdx?_eq_some_iff_getElem] at h4; rcases h4 with ⟨hi, h4, h5⟩
            simp [List.getElem?_eq_getElem hi] at h2
        case _ h4 =>
          simp [List.findIdx?_eq_some_iff_getElem] at h4; rcases h4 with ⟨hi, h4, h5⟩
          simp [List.getElem?_eq_getElem hi] at h2
      case _ h3 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h4⟩
        simp [List.getElem?_eq_getElem hi] at h2
  case _ iname cls_name _ _ _ _ _ _ _ _  mths _ ih =>  -- inst
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h2 <;> try simp at h2
    split at h3 <;> try simp at h3
    case _ h4 =>
    split at h3 <;> try simp at h3
    case _ e =>
    subst e
    simp [Functor.map, Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨mths', h3, h5⟩
    simp [Except.map_eq_ok_iff] at h5; rcases h5 with ⟨scs', h5, h6⟩
    rcases h6 with ⟨fds', h6, h7⟩
    subst G'
    apply Core.lookup_append_some_mpr
    apply Or.inr
    apply And.intro
    · -- clear wf ih h1
      apply mk_inst_fds_IC_lookup_none x h6
    · have e : (x = iname) = False := by grind
      apply Core.lookup_append_some_mpr
      apply Or.inr;
      apply And.intro
      apply mk_inst_scs_IC_lookup_none h5
      apply Core.lookup_append_some_mpr
      apply Or.inr
      simp [Core.lookup, e];
      apply And.intro
      · apply mk_inst_mths_IC_lookup_none x h3
      · cases wf; case _ wf _ => apply ih wf h1 h2


theorem lookup_kind_IC_some {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) (h : ⟦ G ⟧ = .ok G') :
  Intermediate.lookup_kind G x = some K -> Core.lookup_kind G' x = some K
:= by
  intro h1
  unfold Intermediate.lookup_kind at h1
  unfold Core.lookup_kind
  generalize lki_def : Intermediate.lookup x G = lki at *
  generalize lkc_def : Core.lookup x G' = lks at *
  cases lki <;> simp at *
  case _ v =>
  cases v <;> simp [Intermediate.Entry.kind] at *
  case data =>
    subst h1;
    have e := Intermediate.lookup_name_agrees lki_def; simp [Intermediate.Entry.name] at e; subst e
    have lem := lookup_IC_data wf h lki_def
    simp [lem] at lkc_def; subst lks; simp [Core.Entry.kind];
  case odata =>
    subst h1;
    have e := Intermediate.lookup_name_agrees lki_def; simp [Intermediate.Entry.name] at e; subst e
    have lem := lookup_IC_odata wf h lki_def;
    simp [lem] at lkc_def; subst lks; simp [Core.Entry.kind, Core.Kind.mk_cls_kind];


theorem lookup_is_data_IC_some {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) (h : ⟦ G ⟧ = .ok G') :
  Intermediate.is_data c G x -> Core.is_data c G' x
:= by
  intro h1
  simp [Intermediate.is_data, Option.getD_eq_iff] at h1; rcases h1 with ⟨e, h1, h2⟩
  cases e <;> (cases c <;> simp [Intermediate.Entry.is_data] at h2)
  case _ =>
    simp [Core.is_data, Option.getD_eq_iff];
    have e := Intermediate.lookup_name_agrees h1; simp [Intermediate.Entry.name] at e; subst e
    replace h1 := lookup_IC_data wf h h1; simp [h1, Core.Entry.is_data]
  case _ =>
    simp [Core.is_data, Option.getD_eq_iff];
    have e := Intermediate.lookup_name_agrees h1; simp [Intermediate.Entry.name] at e; subst e
    replace h1 := lookup_IC_odata wf h h1; simp [h1, Core.Entry.is_data]


theorem kinding_IC_transfer {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) (h : ⟦ G ⟧ = .ok G') :
  G&Δ ⊢ T : K ->  G'&Δ ⊢ T : K
| .var h1 => .var h1
| .global h1 => .global (lookup_kind_IC_some wf h h1)
| .app h1 h2 => .app (kinding_IC_transfer  wf h h1) (kinding_IC_transfer wf h h2)
| .arrow h1 h2 => .arrow (kinding_IC_transfer  wf h h1) (kinding_IC_transfer wf h h2)
| .all h1 => .all (kinding_IC_transfer wf h h1)
| .eq h1 h2 => .eq (kinding_IC_transfer wf h h1) (kinding_IC_transfer wf h h2)


theorem Ty.data?_transfer {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) (h : ⟦ G ⟧ = .ok G') (T : Core.Ty) :
  Intermediate.Ty.data? c G T -> Core.Ty.data? c G' T
 := by
 intro h1; simp [Intermediate.Ty.data?] at h1; split at h1 <;> simp at *;
 case _ sp => simp [Core.Ty.data?]; rw[sp]; simp; apply lookup_is_data_IC_some wf h h1

theorem spine_kinding_IC_transfer {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) (h : ⟦ G ⟧ = .ok G') (h' : (∀ T, test T -> test' T)):
  Intermediate.SpineKinding v x G test T ->
  Core.SpineKinding v x G' test' T
| .valid h1 h2 h3 h4 h5 =>
  .valid h1
    (by intro i; have lem := h2 i;  apply kinding_IC_transfer wf h lem)
    (kinding_IC_transfer wf h h3)
    (by apply h' _ h4)
    (by intro e i; replace h5 := h5 e i; apply Ty.data?_transfer wf h T.2.2.2.2.2.fst[i] h5)


theorem translate_IC_lookup_none {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} :
  ⟦ G ⟧ = .ok G' ->
  Intermediate.lookup x G = none ->
  Core.lookup x G' = none ∨ x = "loop"
:= by
  intro h1 h2;
  cases decEq x "loop"
  case _ =>
      apply Or.inl
      fun_induction translate_IC generalizing G' <;> simp at *
      case _ =>
        cases h1;
        simp [Core.lookup]; grind
      case _ s _ _ ctors _ ih =>
        simp [Intermediate.lookup] at h2; split at h2; cases h2
        simp [Vec.foldr_or_val_eq_none] at h2; rcases h2 with ⟨h2, h3⟩
        simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h2⟩
        subst h2; simp [Core.lookup]
        case _ e =>
        replace e : (x = s) = False := by grind
        simp [e, Vec.foldr_or_val_eq_none]
        replace ih := ih h1 h2
        case _ ih =>
          apply And.intro;
          apply ih
          intro v v_in_vs; replace v_in_vs := Vec.getElem_of_mem v_in_vs;
          rcases v_in_vs with ⟨i, v_in_vs⟩;
          simp at v_in_vs;
          generalize zdef : Vec.map (fun x_1 => if x = x_1.1.fst then some (Intermediate.Entry.ctor x_1.1.fst x_1.snd x_1.1.snd) else none) ctors.zipIdx  = z at *;
          replace h3 := h3 z[i] Vec.getElem_mem; subst v; simp; intro h; subst x;
          have lem : z[i] = z[i] := rfl
          conv at lem  =>
            lhs
            rw[<-zdef]
          simp at lem; simp [h3] at lem
      case _ s _ _ _ ih =>
        simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
        simp [Intermediate.lookup] at h2
        simp [Functor.map, Except.map_eq_ok_iff] at h3;
        rcases h3 with ⟨t', h3, hh4⟩; subst G'
        split at h2; cases h2
        replace e : (x = s) = False := by grind
        simp [Core.lookup, e]; apply ih h1 h2
      case _ s _ _ _ _ mths _ ih =>
        simp [Functor.map, Except.map_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
        simp [Intermediate.lookup] at h2
        subst G'; split at h2;
        simp at h2;
        case _ e =>
          split at h2;
            case _ h3 =>
            simp [Core.lookup_append_none]
            apply And.intro
            apply findIdx?_none_iff_lookup_name_none.1 h3
            replace e : (x = s) = False := by grind
            simp [Core.lookup, e];
            split at h2
            case _ h4 =>
              apply And.intro
              apply findIdx?_none_iff_lookup_name_none.1 h4
              split at h2 <;> try simp at h2
              case _ h5 =>
                apply And.intro
                · apply findIdx?_none_iff_lookup_fd_name_none.1 h5
                · apply ih h1 h2
              case _ i h5 =>
                simp [List.findIdx?_eq_some_iff_getElem] at h5
                rcases h5 with ⟨hi, h5, h6⟩;
                simp [List.getElem?_eq_getElem hi] at h2
            case _ h4 =>
              simp [List.findIdx?_eq_some_iff_getElem] at h4
              rcases h4 with ⟨hi, h4, h5⟩;
              simp [List.getElem?_eq_getElem hi] at h2
          split at h2;
          simp at h2
          case _ h3 _ h4 =>
            simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h5⟩;
            simp [List.getElem?_eq_getElem hi] at h4
      case _ iname _ _ _ _ _ _ _ _ _ mths _ ih =>
        simp [bind, Except.bind_eq_ok_iff] at h1;
        rcases h1 with ⟨Γ, h1, h3⟩
        split at h3 <;> try simp at h3
        case _ h4 =>
        split at h3 <;> try simp at h3
        case _ e =>
        subst e
        simp [Functor.map, Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨mths', h3, h5⟩
        simp [Except.map_eq_ok_iff] at h5; rcases h5 with ⟨scs', h5, h6⟩
        rcases h6 with ⟨fds', h6, h7⟩
        subst G'; simp [Core.lookup_append_none]
        apply And.intro
        · apply mk_inst_fds_IC_lookup_none x h6
        · apply And.intro
          · simp [Intermediate.lookup] at h2
            split at h2
            subst x; simp at h2
            apply mk_inst_scs_IC_lookup_none h5
          · simp [Core.lookup]; split
            subst x; simp [Intermediate.lookup] at h2
            have e : (x = iname) = False := by grind
            simp [Intermediate.lookup, e] at h2;
            apply And.intro
            apply mk_inst_mths_IC_lookup_none x h3
            apply ih h1 h2
  case _ => apply Or.inr; assumption


theorem translate_IC_spine_kinding_data {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv}
  (wf : ⊢ (Intermediate.Global.data { name := s, kind := K, ctors := ⟨0, #()⟩ } :: G)) (ht : ⟦G⟧ = Except.ok G') :
  Intermediate.SpineKinding (Core.SpCtorVariant.data Core.DataConst.cls) y (Intermediate.Global.data { name := s, kind := K, ctors := ⟨0, #()⟩ } :: G) (Core.Ty.is_data s) T ->
  Core.SpineKinding (Core.SpCtorVariant.data Core.DataConst.cls) y (Core.Global.data 0 s K #() :: G') (Core.Ty.is_data s) T
:= by
  intro h
  cases h; case _ m1 m2 n Δ R Ks1 Ks2 Ts h1 h2 h3 h4 h5 =>
  constructor
  apply h1
  intro i; replace h2 := h2 i;
  apply kinding_IC_transfer (G' := (Core.Global.data 0 s K #() :: G'))
    wf
    (by simp [translate_IC, Functor.map, Except.map_eq_ok_iff, ht]) h2;
  apply kinding_IC_transfer (G' := (Core.Global.data 0 s K #() :: G'))
    wf
    (by simp [translate_IC, Functor.map, Except.map_eq_ok_iff, ht])
    h3
  apply h4
  intro e i; simp at e

theorem translate_IC_spine_kinding_odata {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv}
  (wf : ⊢ (.cons ((Intermediate.Global.classDecl ⟨s, k, K, [], [], []⟩)) G)) (ht : ⟦G⟧ = Except.ok G') :
  Intermediate.SpineKinding (Core.SpCtorVariant.openm) y (Intermediate.Global.classDecl ⟨s, k, K, [], [], []⟩ :: G) (λ _ => true) T ->
  Core.SpineKinding (Core.SpCtorVariant.openm) y (.cons (Core.Global.odata s (Core.Kind.mk_cls_kind K)) G') (λ _ => true) T
:= by apply spine_kinding_IC_transfer wf (by simp [translate_IC, Functor.map, Except.map_eq_ok_iff]; apply ht) (by simp)

theorem mk_inst_mths_IC_wf_sound {G1 G' : Core.GlobalEnv} {mτs : List (String × Core.SpineTy)}
  (wf : ⊢ (G1 ++ Core.Global.octor iname spTy :: G')) :
  mτs.length = mths.length ->
  mk_inst_mths_IC (G1 ++ Core.Global.octor iname spTy :: G') mτs mths =  Except.ok G2 ->
  (∀ (i : Nat) (hi : i < mths.length) (hj : i < mτs.length),
      mτs[i].fst = mths[i].fst ∧ Intermediate.spine_pattern_size mτs[i].snd = Intermediate.method_pattern_size mths[i]) ->
  ⊢ (G2 ++ (G1 ++ Core.Global.octor iname spTy :: G'))
:= by
  intro h0 h1 hi
  generalize Γdef : G1 ++ Core.Global.octor iname spTy :: G' = ΓC at *
  fun_induction mk_inst_mths_IC generalizing G2 <;> try simp at *
  · cases h1; simp; subst Γdef; apply wf
  · case _  mτ_spTy lk ih e1 e2 =>
    subst e1; rcases e2 with ⟨e1, e2, e3⟩; subst e1 e2 e3
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨G, h1, h2⟩;
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨g, h2, h3⟩
    cases h3
    have h1b := mk_inst_mth_IC_wf (Δ := (mτ_spTy.2.fst.list ++ mτ_spTy.2.2.2.fst.list).reverse)
                                  (by subst ΓC;
                                      apply ih h0; intro i hi' hj';
                                      replace hi := hi (i + 1) (by grind) (by grind);
                                      simp at hi; apply hi
                                      apply h1)
                                  h2
                                  rfl
    rcases h1b with ⟨b, ha, ζ, Γ, hb, hc⟩; cases ha
    have lem : ⊢ (G ++ (G1 ++ Core.Global.octor iname spTy :: G')) := by
       rw[<-Γdef] at ih; apply ih h0; intro i hi' hj';
       replace hi := hi (i + 1) (by grind) (by grind);
       simp at hi; apply hi
       rw[<-Γdef] at h1; apply h1

    apply Core.ListGlobalWf.cons
    · apply Core.GlobalWf.inst (Γ := Γ) (ζ := ζ)
      · simp [<-Γdef] at lk; simp [<-Γdef]; apply Core.GlobalWf.drop_lookup_unique (G := G ++ (G1 ++ Core.Global.octor iname spTy :: G')) (G.length) lem; simp; apply lk;
      rfl
      simp; simp at hb; apply hb
      apply hc
    · rw[<-Γdef]; apply lem


theorem mk_inst_scs_IC_wf_sound
  {G1 G' : Core.GlobalEnv} {scτs : List (String × Core.SpineTy)} {scs_pats : List (String × (m : Nat) × Core.Pattern m)}
  (wf : ⊢ (G1 ++ Core.Global.octor iname spTy :: G')) :
  scτs.length = scs_pats.length ->
  mk_inst_scs_IC (G1 ++ Core.Global.octor iname spTy :: G') scτs scs_pats =  Except.ok G2 ->
  (∀ (i : Nat) (hi : i < scs_pats.length) (hj : i < scτs.length),
      scτs[i].fst = scs_pats[i].fst ∧ Intermediate.spine_pattern_size scτs[i].snd = scs_pats[i].2.1) ->
  ⊢ (G2 ++ (G1 ++ Core.Global.octor iname spTy :: G'))
:= by
  intro h0 h1 hi
  generalize Γdef : G1 ++ Core.Global.octor iname spTy :: G' = ΓC at *
  fun_induction mk_inst_scs_IC generalizing G2 <;> try simp at *
  case _ =>cases h1; simp; subst Γdef; apply wf
  case _  mτ_spTy lk ih e1 e2 =>
    subst e1; rcases e2 with ⟨⟨e1, e2⟩, e3⟩; subst e1 e2 e3
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨G, h1, h2⟩;
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨g, h2, h3⟩
    subst G2
    have lem : ⊢ (G ++ (G1 ++ Core.Global.octor iname spTy :: G')) := by
       rw[<-Γdef] at ih; apply ih h0; intro i hi' hj';
       replace hi := hi (i + 1) (by grind) (by grind);
       simp at hi; apply hi
       rw[<-Γdef] at h1; apply h1
    simp [<-Γdef] at h2; have h1b := mk_inst_sc_IC_wf lem h2
    rcases h1b with ⟨t, h3, ζ, Γ, Δ, R, Ts, h4, h⟩
    simp [<-Γdef];
    apply Core.ListGlobalWf.cons
    assumption; assumption

theorem mk_inst_fds_IC_wf_sound
  {G1 G' : Core.GlobalEnv} {fdτs : List (String × Core.SpineTy)} {fds_pats : List (String × (m : Nat) × Core.Pattern m)}
  (lp : EnvHasLoop G')
  (wf : ⊢ (G1 ++ Core.Global.octor iname spTy :: G')) :
  mk_inst_fds_IC (G1 ++ Core.Global.octor iname spTy :: G') fds_pats =  Except.ok G2 ->
  (∀ (i : Nat) (hi : i < fds_pats.length), ∃ (j : Nat) (hj : j < fdτs.length),
      fdτs[j].fst = fds_pats[i].fst ∧ Intermediate.spine_pattern_size fdτs[j].snd = fds_pats[i].2.1) ->
  ⊢ (G2 ++ (G1 ++ Core.Global.octor iname spTy :: G'))
:= by
  intro h1 hi
  generalize Γdef : G1 ++ Core.Global.octor iname spTy :: G' = ΓC at *
  fun_induction mk_inst_fds_IC generalizing G2 <;> try simp at *
  case _ => cases h1; simp; subst Γdef; apply wf
  case _  mτ_spTy lk e1 ih =>
    rcases e1 with ⟨e1, e2⟩; subst e1 e2
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨G, h1, h2⟩;
    simp [Functor.map, Except.map_eq_ok_iff] at h2; rcases h2 with ⟨g, h2, h3⟩
    subst G2
    have lem : ⊢ (G ++ (G1 ++ Core.Global.octor iname spTy :: G')) := by
       rw[<-Γdef] at ih; apply ih; intro i hi'
       replace hi := hi (i + 1) (by grind);
       rcases hi with ⟨j, hj, h⟩
       simp at h; rcases h with ⟨h3, h4⟩; exists j; exists hj
       rw[<-Γdef]at h1; apply h1
    simp [<-Γdef] at h2;
    have h1b := mk_inst_fd_IC_wf
                (by simp [<-List.append_assoc] at lem;
                    have lp' := EnvHasLoop.weaken_append lem; simp [<-List.append_assoc];
                    apply lp'; replace lem := Core.GlobalWf.drop_wf (G ++ G1).length lem; simp at lem
                    simp [EnvHasLoop]; cases lem; case _ =>
                    simp [Core.lookup]
                    split
                    case _ =>
                      subst iname; exfalso; case _ wfhd =>
                      cases wfhd; case _ lk _ =>
                      simp [EnvHasLoop] at lp; simp [lk] at lp
                    case _ => simp [EnvHasLoop] at lp; apply And.intro; apply lp.1; rcases lp.2 with ⟨i, lp⟩; exists i + 1)
                lem h2
    rcases h1b with ⟨t, h3, ζ, Γ, Δ, R, Ts, h4, h⟩
    simp [<-Γdef];
    apply Core.ListGlobalWf.cons
    assumption; assumption

theorem openm_name_never_cls_name {τs : List (String × Core.SpineTy)} :
  (∀ (i : Nat) (hi : i < τs.length), τs[i].fst ≠ s) ->
  Core.lookup s (List.map (fun x => Core.Global.openm x.fst x.snd) τs) = none
:= by
  intro h
  induction τs <;> simp [Core.lookup]
  case _ τ τs ih =>
    split
    case _ e => subst e; replace h := h 0 (by grind); simp at h
    case _ e => apply ih; intro i hi; apply h (i + 1) (by grind)

theorem fd_openm_name_never_cls_name {τs : List (String × List (Fin n) × Fin n × Core.SpineTy)} :
  (∀ (i : Nat) (hi : i < τs.length), τs[i].fst ≠ s) ->
  Core.lookup s (List.map (fun x => Core.Global.openm x.fst x.2.2.2) τs) = none
:= by
  intro h
  induction τs <;> simp [Core.lookup]
  case _ τ τs ih =>
    split
    case _ e => subst e; replace h := h 0 (by grind); simp at h
    case _ e => apply ih; intro i hi; apply h (i + 1) (by grind)


theorem mk_cls_mths_IC_wf_sound
  {Γ : Intermediate.GlobalEnv}
  {G2 G1 G' : Core.GlobalEnv} {mτs : List (String × Core.SpineTy)} {k1 : Nat} {Ks : Vec Core.Kind k1}
  (wfS : ⊢ Γ)
  (tr : ⟦Γ⟧ = .ok G')
  (wf : ⊢ (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')) :
    ((mτs.map (λ x => Core.Global.openm x.1 x.2)) = G2) ->
    (∀ (i : Nat), (hi : i < mτs.length) -> mτs[i].1 ≠ cls_name) ->
    (∀ (i j : Nat), (hi : i < mτs.length) -> (hj : j < mτs.length) -> i ≠ j -> mτs[i].1 ≠ mτs[j].1) ->
     -- class method shapes
  (∀ (i : Nat), (hi : i < mτs.length) ->
    ∃ mn τ, mτs[i] = (mn, τ) ∧
    Intermediate.SpineKinding Core.SpCtorVariant.openm mn (Intermediate.Global.classDecl ⟨cls_name, k1, Ks, [], [], []⟩ :: Γ) (λ _ =>  true) τ) ->

  (∀ (i : Nat), (hi : i < mτs.length) -> ∃ (mn : String) (R T : Core.Ty) (tys : List Core.Ty),
   (T.spine = .some (cls_name, tys)) ∧
   (tys = (List.range k1).reverse.map (t#·)) ∧
   mτs[i] = (mn, ⟨k1, Ks, 0, #(), 1, #(T), R⟩) ∧
    Γ&Ks.list.reverse ⊢ R : ★) ->

    (Core.lookup cls_name G1 = none) ->
    (∀ (i : Nat), (hi: i < mτs.length) -> Core.lookup mτs[i].1 G1 = none) ->
    (∀ (i : Nat), (hi: i < mτs.length) -> Core.lookup mτs[i].1 G' = none) ->

     ⊢ (G2 ++ (G1 ++ (List.cons (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks)) G')))
:= by
  intro h c1 c2 c3 c4 c5 c6 c7
  subst G2
  induction mτs
  case _ => simp; apply wf
  case _ hd tl ih =>
  simp;
  replace ih := ih (by intro i hi; apply c1 (i + 1); simp; apply hi)
                   (by intro i j hi hj ne; apply c2 (i + 1) (j + 1) (by simp; apply hi) (by simp; apply hj) (by simp; apply ne))
                   (by intro i hi; apply c3 (i + 1) (by grind))
                   (by intro i hi; apply c4 (i + 1) (by grind))
                   (by intro i hi; apply c6 (i + 1) (by grind))
                   (by intro i hi; apply c7 (i + 1) (by grind))
  apply Core.ListGlobalWf.cons
  apply Core.GlobalWf.openm
  · rcases hd with ⟨mn, ⟨k1, Ks, nb, Ks2, nc, Ts, R⟩⟩
    clear c2 c6 c7
    replace c3 := c3 0 (by grind)
    rcases c3 with ⟨mn, τ, c3⟩
    simp at c3; rcases c3 with ⟨e1, e2⟩; rcases e1 with ⟨e1, e2⟩; subst e1
    subst τ; cases e2
    case _ Δ _ j1 j2 j3 j4 =>
    replace c4 := c4 0 (by grind)
    rcases c4 with ⟨mn, R, T, tys, T_shape, tys_eq, c4a, c4b⟩
    simp at c4a; rcases c4a with ⟨e1, e2, e3⟩; subst e1 e2
    simp at e3; rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2
    simp at e3; rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2
    simp at e3; rcases e3 with ⟨e1, e2⟩; subst e1 e2
    simp at j2; simp at j3;
    simp;
    subst Δ; apply Core.SpineKinding.valid
    · rfl
    · simp
      have lem : (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')&Ks.list.reverse ⊢ T : ★ := by
          simp [Core.Kinding.spine_lemma T_shape]; exists (Core.Kind.mk_cls_kind Ks)
          apply And.intro
          · apply Core.Kinding.global; simp [Core.lookup_kind, Core.lookup, Core.Entry.kind]
          · exists k1; exists Ks; constructor
            simp [Core.Kind.mk_cls_kind]
            constructor
            · intro i; simp [tys_eq]; apply Core.Kinding.var; simp [List.getElem?_eq_some_iff]; constructor;
              have lem : k1 - 1 - (k1 - 1 - ↑i) = i := by grind
              simp only [lem]; apply Vec.list_get
              omega
            · simp [tys_eq]
      have lem2 : (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')&Ks.list.reverse ⊢ T : ★ := by
            apply Core.Kinding.weaken_global_list wf lem
      apply Core.Kinding.weaken_global_list ih lem2
    · have lemwf : (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')&Ks.list.reverse ⊢ R : ★
            := by have wftr := kinding_IC_transfer wfS tr c4b
                  apply Core.Kinding.weaken_global _ wftr
                  have lem := Core.GlobalWf.drop_wf tl.length ih
                  simp at lem; replace lem := Core.GlobalWf.drop_wf G1.length lem
                  simp at lem; apply lem
      replace lem := lemwf.weaken_global_list (G' := G1) wf;
      replace lem := lem.weaken_global_list (G' := (List.map (fun x => Core.Global.openm x.fst x.snd) tl)) ih;
      simp; apply lem
    · rfl
    · simp [Core.Ty.data?]; rw[T_shape];
      simp [Core.is_data, Option.getD_eq_iff];
      exists (Core.Entry.odata cls_name (Core.Kind.mk_cls_kind Ks))
      apply And.intro
      · apply Core.lookup_append_weaken_left (G1 := List.map (fun x => Core.Global.openm x.fst x.snd) tl) (G2 := (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G'));
        apply openm_name_never_cls_name (by intro i hi; apply c1 (i + 1) (by grind))
        apply Core.lookup_append_weaken_left (G1 := G1) (G2 := Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')
        apply c5
        simp [Core.lookup]
      · simp [Core.Entry.is_data]
  · simp [Core.lookup_append_none]
    apply And.intro
    · clear c1 c3 c4 c5 c6 c7 ih tr wf wfS
      replace c2 := c2 0 (hi := by grind); simp at c2
      have lem : ∀ (j : Nat), (hj : j < tl.length) -> hd.fst ≠ tl[j].fst := by intro j hj; replace c2 := c2 (j + 1) (by grind) (by simp); simp; apply c2
      clear c2
      induction tl <;> simp [Core.lookup]
      split
      simp at lem; replace lem := lem 0 (by grind); simp at lem; contradiction
      case _ hd tl ih _ => apply ih; intro j hj; apply lem (j + 1) (by grind)
    · apply And.intro
      · apply c6 0 (by grind)
      · simp [Core.lookup]
        · split
          · subst cls_name; simp; apply c1 0 (by grind) rfl
          · apply c7 0 (by grind)
  · apply ih

theorem mk_cls_scs_IC_wf_sound
  {Γ : Intermediate.GlobalEnv}
  {G2 G1 G' : Core.GlobalEnv} {scτs : List (String × Core.SpineTy)} {k1 : Nat} (Ks : Vec Core.Kind k1)
  (wfS : ⊢ Γ)
  (tr : ⟦Γ⟧ = .ok G')
  (wf : ⊢ (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')) :
    ((scτs.map (λ x => Core.Global.openm x.1 x.2)) = G2) ->
    (∀ (i : Nat), (hi : i < scτs.length) -> scτs[i].1 ≠ cls_name) ->
    (∀ (i j : Nat), (hi : i < scτs.length) -> (hj : j < scτs.length) -> i ≠ j -> scτs[i].1 ≠ scτs[j].1) ->
    (∀ (i : Nat), (hi : i < scτs.length) ->
     ∃ (mn : String) (R T : Core.Ty) (tys : List Core.Ty) (SC : String) (tys2 : List (Fin k1)),
       T.spine = some (cls_name, tys) ∧
       tys = List.map (fun x => t#x) (List.range k1).reverse ∧
       R.spine = some (SC, tys2.map (t#·)) ∧
       scτs[i] = (mn, ⟨k1, Ks, 0, #(), 1, #(T), R⟩) ∧
       Intermediate.is_data Core.DataConst.opn Γ SC = true ∧ Γ&Ks.list.reverse ⊢ R : ★) ->
    (Core.lookup cls_name G1 = none) ->
    (∀ (i : Nat), (hi: i < scτs.length) -> Core.lookup scτs[i].1 G1 = none) ->
    (∀ (i : Nat), (hi: i < scτs.length) -> Core.lookup scτs[i].1 G' = none) ->
     ⊢ (G2 ++ (G1 ++ (List.cons (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks)) G')))
:= by
  intro h c1 c2 c3 c4 c5 c6
  subst G2
  induction scτs
  case _ => simp; apply wf
  case _ hd tl ih =>
  simp;
  replace ih := ih (by intro i hi; apply c1 (i + 1); simp; apply hi)
                   (by intro i j hi hj ne; apply c2 (i + 1) (j + 1) (by simp; apply hi) (by simp; apply hj) (by simp; apply ne))
                   (by intro i hi;
                       replace c3 := c3 (i + 1) (by grind)
                       rcases c3 with ⟨mn, R, T, tys, SC, tys2, T_shape, tys_eq, R_shape, c3a, c3b, c3c⟩
                       exists mn; exists R; exists T; exists tys; exists SC; exists tys2)
                   (by intro i hi; apply c5 (i + 1) (by grind))
                   (by intro i hi; apply c6 (i + 1) (by grind))
  obtain ⟨mn, k1, Ks, nb, Ks2, nc, Ts, R⟩ := hd
  replace c3 := c3 0; simp at c3;
  rcases c3 with ⟨mn, R, T, tys, T_shape, tys_eq, SC, tys2, c3a, c3b, c3c⟩;
  rcases c3a with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
  rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
  rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
  rcases e3 with ⟨e1, e2⟩; subst e1 e2
  apply Core.ListGlobalWf.cons
  · apply Core.GlobalWf.openm;
    · apply Core.SpineKinding.valid
      rfl
      · simp
        have lem : (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')&Ks.list.reverse ⊢ T : ★ := by
          simp [Core.Kinding.spine_lemma T_shape]; exists (Core.Kind.mk_cls_kind Ks)
          apply And.intro
          · apply Core.Kinding.global; simp [Core.lookup_kind, Core.lookup, Core.Entry.kind]
          · exists k1; exists Ks; constructor
            simp [Core.Kind.mk_cls_kind]
            constructor
            · intro i; simp [tys_eq]; apply Core.Kinding.var; simp [List.getElem?_eq_some_iff]; constructor;
              have lem : k1 - 1 - (k1 - 1 - ↑i) = i := by grind
              simp only [lem]; apply Vec.list_get
              omega
            · simp [tys_eq]
        have lem2 : (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')&Ks.list.reverse ⊢ T : ★ := by
            apply Core.Kinding.weaken_global_list wf lem
        apply Core.Kinding.weaken_global_list ih lem2

      · have lem : G'&Ks.list.reverse ⊢ R : ★
            := by apply kinding_IC_transfer wfS tr c3c
        replace lem := lem.weaken_global (g := Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks))
                                         (by have lem := Core.GlobalWf.drop_wf G1.length wf; simp at lem; apply lem)
        replace lem := lem.weaken_global_list (G' := G1) wf;
        replace lem := lem.weaken_global_list (G' := (List.map (fun x => Core.Global.openm x.fst x.snd) tl)) ih;
        simp; apply lem
      rfl
      · simp [Core.Ty.data?]; rw[T_shape]; simp;
        simp [Core.is_data, Option.getD_eq_iff];
        exists (Core.Entry.odata cls_name (Core.Kind.mk_cls_kind Ks))
        apply And.intro
        · apply Core.lookup_append_weaken_left (G1 := List.map (fun x => Core.Global.openm x.fst x.snd) tl) (G2 := (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G'));
          · apply openm_name_never_cls_name (by intro i hi; apply c1 (i + 1) (by grind))
          · apply Core.lookup_append_weaken_left (G1 := G1) (G2 := Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')
            · apply c4
            · simp [Core.lookup]
        · simp [Core.Entry.is_data]
    · simp [Core.lookup_append_none]
      apply And.intro
      · simp at c2; replace c2 := c2 0; simp at c2;
        have lem : ∀ (j : Nat) (hj : j < tl.length), tl[j].fst ≠ mn := by intro i hj; symm; apply c2 (i + 1) (by grind) (by simp)
        apply openm_name_never_cls_name lem
      · apply And.intro
        apply c5 0 (by grind)
        replace c1 := c1 0; simp at c1;
        have e : (mn = cls_name) = False := by grind
        simp [Core.lookup, e];
        apply c6 0 (by simp)
  · apply ih



theorem mk_cls_fds_IC_wf_sound
  {Γ : Intermediate.GlobalEnv}
  {G2 G1 G' : Core.GlobalEnv} {k1 : Nat} {Ks : Vec Core.Kind k1}
  {fdτs : List (String × List (Fin k1) × Fin k1 × Core.SpineTy)}
  (wfS : ⊢ Γ)
  (tr : ⟦Γ⟧ = .ok G')
  (wfI : Intermediate.lookup cls_name Γ = none ∧ cls_name ≠ "loop")
  (wf : ⊢ (G1 ++ Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')) :
    ((fdτs.map (λ x => Core.Global.openm x.1 x.2.2.2)) = G2) ->
    (∀ (i : Nat), (hi : i < fdτs.length) -> fdτs[i].1 ≠ cls_name) ->
    (∀ (i j : Nat), (hi : i < fdτs.length) -> (hj : j < fdτs.length) -> i ≠ j -> fdτs[i].1 ≠ fdτs[j].1) ->
    (∀ (i : Nat), (hi : i < fdτs.length) ->
     ∃ (mn : String) (dms : List (Fin k1)) (det : Fin k1) (τ : Core.SpineTy),
       fdτs[i] = (mn, dms, det, τ) ∧
       Intermediate.SpineKinding Core.SpCtorVariant.openm mn (Intermediate.Global.classDecl ⟨cls_name, k1, Ks, [], [], []⟩ :: Γ) (λ _ => true) τ ) ->
    (Core.lookup cls_name G1 = none) ->
    (∀ (i : Nat), (hi: i < fdτs.length) -> Core.lookup fdτs[i].1 G1 = none) ->
    (∀ (i : Nat), (hi: i < fdτs.length) -> Core.lookup fdτs[i].1 G' = none) ->
     ⊢ (G2 ++ (G1 ++ (List.cons (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks)) G')))
:= by
  intro h c1 c2 c3 c4 c5 c6
  subst G2
  induction fdτs
  case _ => simp; apply wf
  case _ hd tl ih =>
  simp;
  replace ih := ih (by intro i hi; apply c1 (i + 1); simp; apply hi)
                   (by intro i j hi hj ne; apply c2 (i + 1) (j + 1) (by simp; apply hi) (by simp; apply hj) (by simp; apply ne))
                   (by intro i hi;
                       replace c3 := c3 (i + 1) (by grind)
                       rcases c3 with ⟨mn, dms, det, τ, c3a⟩
                       exists mn; exists dms; exists det; exists τ)
                   (by intro i hi; apply c5 (i + 1) (by grind))
                   (by intro i hi; apply c6 (i + 1) (by grind))
  obtain ⟨mn, dms, det, τ⟩ := hd
  replace c3 := c3 0; simp at c3;
  rcases c3 with ⟨mn, dms, det, τ, c3⟩;
  rcases c3 with ⟨⟨e1, e2, e3, e4⟩, c3⟩
  subst e1 e2 e3 e4
  apply Core.ListGlobalWf.cons
  · apply Core.GlobalWf.openm;
    · simp;
      have ihwf := Core.GlobalWf.drop_wf tl.length ih; simp at ihwf
      replace ihwf := Core.GlobalWf.drop_wf G1.length ihwf; simp at ihwf
      have lemtr : ⟦(Intermediate.Global.classDecl ⟨cls_name, k1, Ks, [], [], []⟩ :: Γ)⟧ = Except.ok (Core.Global.odata cls_name (Core.Kind.mk_cls_kind Ks) :: G')
        := by simp [translate_IC, Functor.map, Except.map_eq_ok_iff]; apply tr
      have lemwf : ⊢ (Intermediate.Global.classDecl ⟨cls_name, k1, Ks, [], [], []⟩ :: Γ)
        := by apply Intermediate.ListGlobalWf.cons;
              · apply Intermediate.GlobalWf.classDecl;
                apply wfI
                repeat simp
              · apply wfS


      replace c3 := spine_kinding_IC_transfer (test := λ _ => true) (test' := λ _ => true) lemwf lemtr (by simp) c3
      cases c3; case _ j1 j2 j3 j4 j5 =>
      apply Core.SpineKinding.valid
      apply j1
      intro i; replace j2 := j2 i; replace j2 := j2.weaken_global_list wf; replace j2 := j2.weaken_global_list ih; apply j2
      replace j3 := j3.weaken_global_list wf; replace j3 := j3.weaken_global_list ih; apply j3
      simp
      simp at j5; simp; intro i; replace j5 := j5 i;
      replace j5 := Core.Ty.data?_global_weaken_list wf j5; replace j5 := Core.Ty.data?_global_weaken_list ih j5
      apply j5

    · simp [Core.lookup_append_none]; apply And.intro
      simp [<-findIdx?_none_iff_lookup_fd_name_none]; intro x dems det τ h
      replace h := List.getElem_of_mem h
      rcases h with ⟨i, hi, h⟩; replace c2 := c2 0 (i + 1) (by simp) (by grind) (by grind); simp [h] at c2; apply c2
      apply And.intro
      · replace c5 := c5 0 (by simp); simp at c5; apply c5
      · replace c6 := c6 0 (by simp); simp at c6;
        replace c1 := c1 0 (by simp); simp at c1
        have e : (mn = cls_name) = False := by grind
        simp [Core.lookup, e]; apply c6
  · apply ih




theorem loop_Γ_wf :  ⊢
    [Core.Global.inst "loop" #() (Core.Term.spctor Core.SpCtorVariant.openm "loop" #(t#0) #() Fun.Vec.nil),
      Core.Global.openm "loop" ⟨1, (#(★), ⟨0, (#(), ⟨0, (#(), t#0)⟩)⟩)⟩]
:= by
  apply Core.ListGlobalWf.cons
  · apply Core.GlobalWf.inst
    simp [Core.lookup]; apply And.intro; rfl; rfl; rfl
    apply Core.PatternBinders.zero;
    apply Core.Typing.spctor
    simp [Core.lookup_spine_type, Core.lookup, Core.Entry.spine_type];
    apply And.intro; rfl
    apply And.intro; rfl
    apply And.intro; rfl
    rfl
    rfl
    simp
    simp; apply Core.Kinding.var; simp
    intro i; apply i.elim0
    intro i; apply i.elim0
    simp
    simp
    simp
  · apply Core.ListGlobalWf.cons
    · apply Core.GlobalWf.openm
      · apply Core.SpineKinding.valid
        rfl; intro i; apply i.elim0;
        simp; apply Core.Kinding.var; simp
        rfl
        simp
      · simp [Core.lookup]
    · constructor



theorem translate_IC_wf_sound {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) :
  ⟦ G ⟧ = .ok G' ->
  ⊢ G' ∧ EnvHasLoop G'
:= by
  intro h
  fun_induction translate_IC generalizing G' <;> simp [pure, bind] at h
  case _ =>
    cases h;
    apply And.intro
    apply loop_Γ_wf
    simp [EnvHasLoop, Core.lookup]; exists 0
  case _ s K n ctors _ ih => -- data
    simp [Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h, h1⟩
    cases h1
    have wf' := wf
    cases wf; case _ wftl wfhd =>
    cases wfhd; case _ c1 c2 c3 =>
    have lemwf : ⊢ (Core.Global.data n s K ctors :: Γ') := by
      apply Core.ListGlobalWf.cons
      apply Core.GlobalWf.data
      intro i y T e; replace c3 := c3 i y T e; rcases c3 with ⟨c1', c2', c3'⟩;
      apply And.intro; apply translate_IC_spine_kinding_data (by constructor; constructor; intro i; apply i.elim0; simp; apply c1; apply wftl) h c1';
      apply And.intro;
      · apply c2'
      · have lem := translate_IC_lookup_none h c3'.2; grind
      apply c2
      · have lem := translate_IC_lookup_none h c1.1; grind -- apply
      have lem := translate_IC_lookup_none h c1.1; grind -- apply ih wftl h
    replace ih := ih wftl h
    have e : ("loop" = s) = False := by grind
    apply And.intro
    · apply lemwf
    apply EnvHasLoop.weaken lemwf ih.2

  case _ s T t _ ih => -- defn
    simp [Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h, t', h1, h2⟩
    cases h2;
    cases wf; case _ wftl wfhd =>
    cases wfhd; case _ lk h2 =>
    replace ih := ih wftl h
    have lemwf : ⊢ (Core.Global.defn s T t' :: Γ') := by
      apply Core.ListGlobalWf.cons
      apply Core.GlobalWf.defn
      · apply kinding_IC_transfer wftl h h2
      · apply type_directed_translation_soundness
        apply ih.1
        apply h1
      · have lem := translate_IC_lookup_none h lk.1; grind
      apply ih.1
    apply And.intro
    apply lemwf
    have e : ("loop" = s) = False := by grind
    simp [EnvHasLoop]; apply And.intro
    simp [Core.lookup, e]; apply ih.2.1
    rcases ih with ⟨_, _, i, ih⟩; exists i + 1

  case _ s k1 Ks fds sds mths _ ih => -- class
    rw[Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h, h1⟩; simp [Except.pure] at h1; subst G';
    cases wf; case _ wftl wfhd =>
    cases wfhd; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    replace ih := ih wftl h
    have lem : ⊢ (Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ') := by
      constructor; constructor;
      have lem := translate_IC_lookup_none h c1.1; grind
      apply ih.1
    have loop_pred : EnvHasLoop (Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ') := by
      apply EnvHasLoop.weaken lem ih.2

    generalize mthsGdef : (List.map (fun x => Core.Global.openm x.fst x.snd) mths) = mthsG at *
    generalize fdsGdef : (List.map (fun x => Core.Global.openm x.fst x.2.2.2) fds) = fdsG at *
    generalize scGdef : (List.map (fun x => Core.Global.openm x.fst x.snd) sds) = scsG at *

    have fdsΓwf : ⊢ (fdsG ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ') := by
      apply mk_cls_fds_IC_wf_sound (G1 := []) (G2 := fdsG) (G' := Γ') wftl h c1
      simp; apply lem
      apply fdsGdef
      intro i hi; replace c3 := c3 i hi; apply c3.1
      apply c2
      apply c4
      simp [Core.lookup]
      simp [Core.lookup]
      intro i hi; replace c3 := c3 i hi; have lem := translate_IC_lookup_none h c3.2.1; grind

    have loop_pred_fdsΓ : EnvHasLoop (fdsG ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ') := by
      apply EnvHasLoop.weaken_append fdsΓwf loop_pred

    have scsΓwf : ⊢ (scsG ++ (fdsG ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ')) := by
      clear c4 c7 c12 c13
      apply mk_cls_scs_IC_wf_sound (G1 := fdsG) (G2 := scsG) (G' := Γ')
      · apply wftl
      · apply h
      · simp; apply fdsΓwf
      · apply scGdef
      · intro i hi; replace c6 := c6 i hi; apply c6.1
      · apply c5
      · apply c8
      · rw[<-fdsGdef]; apply fd_openm_name_never_cls_name; intro i hi; replace c3 := c3 i hi; apply c3.1
      · intro i hi; replace c6 := c6 i hi; have lem := translate_IC_lookup_none h c6.2.1;
        rw[<-fdsGdef]; apply fd_openm_name_never_cls_name; intro j hj h; apply c9 i j hi hj; symm; apply h
      · intro i hi; replace c6 := c6 i hi; have lem := translate_IC_lookup_none h c6.2.1; grind
    have wfscsΓassoc : ⊢ ((scsG ++ fdsG) ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ') := by  grind

    have loop_pred_scsΓ : EnvHasLoop (scsG ++ (fdsG ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ')) := by apply EnvHasLoop.weaken_append scsΓwf loop_pred_fdsΓ

    have mthsΓwf : ⊢ (mthsG ++ ((scsG ++ fdsG) ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ'))
        := by
      apply mk_cls_mths_IC_wf_sound (G1 := (scsG ++ fdsG)) (G' := Γ')
      · apply wftl
      · apply h
      · simp; apply scsΓwf
      · apply mthsGdef
      · intro i hi; replace c11 := c11 i hi; apply c11.1
      · apply c10
      · apply c12
      · intro i hi; replace c13 := c13 i hi;
        rcases c13 with ⟨mn, R, T, tys, c9a, c9b, c9c, c9d⟩;
        exists mn; exists R; exists T; exists tys;
      · clear c8 c7 c12 c13 -- clear c1 c2 c4 c5 c6 c7 c8 c9;
        rw[<-scGdef, <-fdsGdef];
        simp [Core.lookup_append_none]
        apply And.intro
        · apply openm_name_never_cls_name; intro i hi; replace c6 := c6 i hi; apply c6.1
        · apply fd_openm_name_never_cls_name; intro i hi; replace c3 := c3 i hi; apply c3.1
      · intro i hi; simp [Core.lookup_append_none];
        apply And.intro
        · rw[<-scGdef]; apply openm_name_never_cls_name; intro j hj h; apply c15 i j hi hj; symm; apply h
        · rw[<-fdsGdef]; apply fd_openm_name_never_cls_name; intro j hj h; apply c14 i j hi hj; symm; apply h
      · intro i hi; replace c11 := c11 i hi; have lem := translate_IC_lookup_none h c11.2.1; grind

    have loop_pred_mthsΓ : EnvHasLoop (mthsG ++ ((scsG ++ fdsG) ++ Core.Global.odata s (Core.Kind.mk_cls_kind Ks) :: Γ'))
      := by apply EnvHasLoop.weaken_append mthsΓwf (by simp; apply loop_pred_scsΓ)

    apply And.intro
    · simp at mthsΓwf; apply mthsΓwf
    · simp at loop_pred_mthsΓ; apply loop_pred_mthsΓ

  case _ iname cls_name k1 k2 k3 Ks1 Ks2 As fds scs mths G ih => -- inst
    simp [Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h, h1⟩;
    split at h1 <;> try simp at h1
    case _ h2 =>
    split at h1 <;> try simp at h1
    case _ cls_name _ fds_τs scs_τs m_τs e =>
    subst e
    simp [Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨msΓ, h1, h3⟩
    rcases h3 with ⟨scsΓ, h3, h4⟩;
    rcases h4 with ⟨fdsΓ, h4, h5⟩
    cases h5
    cases wf; case _ mτs _ wftl wfhd =>
    cases wfhd; case _ scsτs mτs j1 fdτs j3 j4 j5 j6 j7 j8 j9 =>
    replace ih := ih wftl h
    generalize odef : Core.Global.octor iname ⟨k1, Ks1, k2, Ks2, k3, As, (gt#cls_name).mkApps_nats ((List.range k1).map (·+k2)).reverse⟩ = octr at *

    have lemwf : Core.GlobalWf Γ' octr
    := by rw[<-odef]; apply Core.GlobalWf.octor
          · apply spine_kinding_IC_transfer wftl h (test := Intermediate.Ty.data? Core.DataConst.opn G)
            · intro T c; apply Ty.data?_transfer wftl h T c
            · apply j4
          · have lem := translate_IC_lookup_none h j1.1; grind
    replace ihwf := Core.ListGlobalWf.cons lemwf ih.1
    replace loop_pred := EnvHasLoop.weaken ihwf ih.2
    simp [h2] at j3;
    rcases j3 with ⟨e1, e2, e3, e4, e5⟩
    subst e1; simp at e2; subst e2; simp at e3; subst e3
    subst e4 e5


    have msΓwf : ⊢ (msΓ ++ (octr :: Γ')) := by
      rw[<-odef]; apply mk_inst_mths_IC_wf_sound (G1 := []) (G2 := msΓ) (G' := Γ')
      simp; rw[<-odef] at ihwf; apply ihwf
      apply j7
      rw[<-odef] at h1; apply h1
      intro i hi hj; apply j8 i hi

    have loop_pred_msΓ : EnvHasLoop (msΓ ++ octr :: Γ')
      := by apply EnvHasLoop.weaken_append msΓwf loop_pred

    have scsΓwf : ⊢ (scsΓ ++ (msΓ ++ octr :: Γ')) := by
      rw[<-odef]; apply mk_inst_scs_IC_wf_sound (G1 := msΓ) (G2 := scsΓ) (G' := Γ')
      simp; rw[<-odef] at msΓwf; apply msΓwf
      apply j6
      rw[<-odef] at h3; apply h3
      intro i hi hj; apply j9 i hi

    have loop_pred_scsΓ : EnvHasLoop (scsΓ ++ (msΓ ++ (octr :: Γ')))
      := by apply EnvHasLoop.weaken_append scsΓwf loop_pred_msΓ

    have fdsΓwf : ⊢ (fdsΓ ++ ((scsΓ ++ msΓ) ++ octr :: Γ')) := by
      rw[<-odef]; apply mk_inst_fds_IC_wf_sound (G1 := scsΓ ++ msΓ) (G2 := fdsΓ) (G' := Γ') (fds_pats := fds) (fdτs := fds_τs.map (λ x => (x.1, x.2.2.2)))
      · apply ih.2
      · simp; rw[<-odef] at scsΓwf; apply scsΓwf
      · simp; simp only [<-odef] at h4; apply h4
      · intro i hi; replace j5 := j5 i hi; grind
    have loop_pred_fdsΓ : EnvHasLoop (fdsΓ ++ (scsΓ ++ (msΓ ++ (octr :: Γ'))))
      := by apply EnvHasLoop.weaken_append (by simp at fdsΓwf; apply fdsΓwf) loop_pred_scsΓ

    apply And.intro
    simp at fdsΓwf; apply fdsΓwf
    apply loop_pred_fdsΓ


theorem translate_IC_lookup_openm {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G) :
  ⟦ G ⟧ = .ok G' ->
  Core.lookup mn G' = some (Core.Entry.openm mn ⟨na, (Ks1, ⟨nb, (Ks2, ⟨nc, (Ts, R)⟩)⟩)⟩) ->
  (∃ cls mthTy, Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls mthTy ⟨na, (Ks1, ⟨nb, (Ks2, ⟨nc, (Ts, R)⟩)⟩)⟩)) ∨ mn = "loop"
:= by
  intro h1 h2
  have wf' := translate_IC_wf_sound wf h1
  cases decEq "loop" mn
  case _ ne =>
     replace wf' := wf'.1
     simp at h1 h2
     apply Or.inl
     fun_induction translate_IC generalizing G' mn <;> try simp at *
     case _ =>
       simp [pure, Except.pure] at h1; subst h1; simp [Core.lookup] at h2
       rcases h2 with ⟨e1, e2, e3, e4⟩; subst e1 e3; simp at e4;
       rcases e4 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
       rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
       rcases e3 with ⟨e1, e2⟩; subst e1 e2
       simp [Intermediate.lookup]; apply ne; apply e2
     case _ s _ _ ctors _ ih =>
       cases wf; case _ wftl wfhd =>
       cases wfhd; case _ c1 c2 c3 =>
       simp [Functor.map, Except.map_eq_ok_iff] at h1;
       rcases h1 with ⟨Γ', h1, h2⟩; subst G'
       simp [Core.lookup] at h2; split at h2 <;> try simp at h2
       replace h2 := Vec.foldr_or h2
       cases h2
       exfalso; case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
       case _ h2 =>
         cases wf'; case _ wftl' wfhd' =>
         replace ih := ih wftl h1 h2.2 ne wftl';
         rcases ih with ⟨cls, mthTy, ih⟩;
         have e : (mn = s) = False := by grind
         simp[Intermediate.lookup, e, Vec.foldr_or_val_some]
         apply And.intro
         exists cls; exists mthTy
         intro i h;
         generalize zdef : Vec.map (fun x => if mn = x.1.fst then some (Core.Entry.ctor x.1.fst x.snd x.1.snd) else none) ctors.zipIdx = z at *
         have lem : z[i] = z[i] := rfl
         conv at lem =>
           rhs
           rw[<-zdef]
         simp [h] at lem; replace h2 := h2.1 z[i] Vec.getElem_mem; simp[lem] at h2

     case _ ih =>  -- defn
       cases wf; case _ wftl _ =>
       simp [bind, Except.bind_eq_ok_iff] at h1
       rcases h1 with ⟨Γ', h1, h3⟩
       simp [Functor.map, Except.map_eq_ok_iff] at h3
       rcases h3 with ⟨t', h3, h4⟩; subst G'
       simp [Core.lookup] at h2
       split at h2 <;> try simp at h2
       cases wf'; case _ wftl' wfhd' =>
       replace ih := ih wftl h1 h2 ne wftl';
       rcases ih with ⟨cls, ih⟩
       exists cls; simp [Intermediate.lookup]
       split
       contradiction
       apply ih

     case _ cls_name kU _ fds scs mths _ ih => -- openm
       cases wf; case _ wftl wfhd =>
       simp [Functor.map, Except.map_eq_ok_iff] at h1;
       rcases h1 with ⟨Γ', h1, h2⟩; subst G'
       replace h2 := Core.lookup_append_some wf' h2
       cases h2
       case _ h2 =>
         cases wfhd; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 =>
         exists cls_name; exists .clsMth;
         simp [Intermediate.lookup];
         split
         case _ e => -- mn = cls_name
           exfalso;
           subst e; simp at *; exfalso;
           replace h2 := Core.lookup_some_then_idx_some h2;
           rcases h2 with ⟨i, h2⟩; simp at h2
           simp [List.getElem?_eq_some_iff] at h2; rcases h2 with ⟨hi, h2⟩
           replace c10 := c10 i hi; simp [h2] at c10;
         case _ =>
           have lem := lookup_name_match_implies_some_contra h2
           rcases lem with ⟨i, lem, lem1⟩
           rw [lem]; simp; simp [List.findIdx?_eq_some_iff_getElem] at lem; rcases lem with ⟨hi, lem, h3⟩
           simp [List.getElem?_eq_getElem hi]
           apply And.intro
           · symm; assumption
           · simp [List.getElem?_eq_getElem hi] at lem1; rw[lem1]
       case _ h2 =>
         rcases h2 with ⟨h1', h2⟩
         replace wf' := Core.GlobalWf.drop_wf mths.length wf'; simp at wf'
         replace h2 := Core.lookup_append_some wf' h2
         simp [Intermediate.lookup]
         split
         case _ e => -- mn = cls_name
           subst e
           cases h2
           case _ h2 =>
             cases wfhd; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 =>
             replace h2 := lookup_name_match_implies_some_contra h2
             rcases h2 with ⟨i, h2, h3⟩; simp [List.getElem?_eq_some_iff] at h3; rcases h3 with ⟨hi, h3⟩
             replace c1 := c1 i hi; simp [h3] at c1
           case _ h2 =>
             replace wf' := Core.GlobalWf.drop_wf scs.length wf'; simp at wf'
             rcases h2 with ⟨h2, h3⟩
             replace h2 := Core.lookup_append_some wf' h3
             cases h2
             case _ h2 =>
               replace h2 := lookup_fd_name_match_implies_some_contra h2
               rcases h2 with ⟨i, dms, det, h2, h4⟩
               cases wfhd; case _ c1 _ _ _ _ _ _ _ _ _ _ _ _ =>
                 simp [List.getElem?_eq_some_iff] at h4; rcases h4 with ⟨hi, h4⟩
                 replace c1 := c1 i hi; simp [h4] at c1
             case _ h2 =>
               rcases h2 with ⟨h2, h4⟩
               replace wf' := Core.GlobalWf.drop_wf fds.length wf'; simp at wf'
               simp [Core.lookup] at h4
         case _ =>
           cases h2
           case _ h2 =>
             exists cls_name; exists .supCls
             have lem := lookup_name_match_implies_some_contra h2
             rcases lem with ⟨i, lem, lem1⟩
             rw [lem]; simp; simp [List.findIdx?_eq_some_iff_getElem] at lem; rcases lem with ⟨hi, lem, h3⟩
             simp [List.getElem?_eq_getElem hi]
             simp [List.getElem?_eq_getElem hi] at lem1
             replace h1' := findIdx?_none_iff_lookup_name_none.2 h1'
             rw[h1']; simp; simp [lem1]
           case _ h2 =>
             replace wf' := Core.GlobalWf.drop_wf scs.length wf'; simp at wf'
             rcases h2 with ⟨h2, h3⟩
             rw [<-findIdx?_none_iff_lookup_name_none] at h1'
             rw [<-findIdx?_none_iff_lookup_name_none] at h2
             rw[h1']; simp; rw[h2]; simp;
             have e : (mn = cls_name) = False := by grind
             replace h3 := Core.lookup_append_some wf' h3;
             cases h3
             case _ h3 =>
               exists cls_name; exists .funDep
               replace h3 := lookup_fd_name_match_implies_some_contra h3
               rcases h3 with ⟨i, dms, det, h3, h4⟩; simp [h3, h4]
             case _ h3 =>
               rcases h3 with ⟨h3, h4⟩
               rw [<-findIdx?_none_iff_lookup_fd_name_none] at h3
               simp [h3]
               replace wf' := Core.GlobalWf.drop_wf fds.length wf'; simp at wf'
               cases wf'; case _ wf' _ =>
               simp [Core.lookup, e] at h4
               apply ih wftl h1 h4 ne wf'

     case _ iname cls_name _ _ _ _ _ _ fds scs mths _ ih => -- inst
       simp[bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h3, h1⟩
       simp [Functor.map, Except.map] at h1
       split at h1 <;> try simp at h1
       case _ h4 =>
       split at h1 <;> try simp at h1
       case _ e =>
       subst e
       simp [Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨mths', h1, h5⟩
       rcases h5 with ⟨scs', h5, h6⟩
       split at h6 <;> try simp at h6
       case _ fds' h7 =>
       subst G'
       cases wf; case _ Γ wftl wfhd =>
       replace ih := @ih mn _ wftl h3
       cases wfhd; case _ c1 c2 c3 c4 =>
       simp at h7;
       simp [Intermediate.lookup]; split
       case _ e =>
         exfalso; subst e;
         replace h2 := Core.lookup_append_some wf' h2;
         cases h2
         case _ h2 =>
           -- clear c2 wf' c1 c3 c4 ih;
           replace h1 := mk_inst_mths_IC_lookup_none (x := mn) h1
           replace h5 := mk_inst_scs_IC_lookup_none (x := mn) h5
           replace h7 := mk_inst_fds_IC_lookup_none (x := mn) h7
           simp [h7] at h2
         case _ h2 =>
           replace h1 := mk_inst_mths_IC_lookup_none (x := mn) h1
           rcases h2 with ⟨h3, h2⟩
           replace wf' := (Core.GlobalWf.drop_wf fds'.length wf'); simp at wf';
           replace h2 := Core.lookup_append_some wf' h2;
           cases h2
           case _ h2 => replace h5 := mk_inst_scs_IC_lookup_none (x := mn) h5; simp [h5] at h2
           case _ h2 =>
             rcases h2 with ⟨h2, h4⟩
             replace wf' := (Core.GlobalWf.drop_wf scs'.length wf'); simp at wf';
             replace h4 := Core.lookup_append_some wf' h4;
             simp [Core.lookup] at h4
             simp [h1] at h4
       replace h2 := Core.lookup_append_some wf' h2;
       cases h2;
       case _ h2 =>
         replace h7 := mk_inst_fds_IC_lookup_none mn h7
         simp [h7] at h2
       case _ e h2 =>
         rcases h2 with ⟨h4, h2⟩
         replace wf' := (Core.GlobalWf.drop_wf fds'.length wf'); simp at wf'
         replace h2 := Core.lookup_append_some wf' h2;
         cases h2
         case _ h2 =>
           replace h5 := mk_inst_scs_IC_lookup_none (x := mn) h5
           simp [h5] at h2
         case _ h2 =>
           replace wf' := (Core.GlobalWf.drop_wf scs'.length wf'); simp at wf';
           rcases h2 with ⟨h5, h2⟩
           replace h2 := Core.lookup_append_some wf' h2;
           cases h2
           case _ h2 =>
             replace h1 := mk_inst_mths_IC_lookup_none (x := mn) h1
             exfalso; simp [h1] at h2;
           case _ h2 =>
             replace e : (mn = iname) = False := by grind
             simp [Core.lookup, e] at h2;
             rcases h2 with ⟨h1, h2⟩
             replace wf' := Core.GlobalWf.drop_wf mths'.length wf'; simp at wf'
             cases wf'; case _ wf' _ =>
             apply ih h2 ne wf'
  case _ => grind

theorem translate_IC_sound {G : Intermediate.GlobalEnv} {G' : Core.GlobalEnv} (wf : ⊢ G):
  Ω G ->
  ⟦ G ⟧ = .ok G' ->
  Ω G'
:= by
  intro oe h1
  intro x na nb nc Ks1 Ks2 Ts R q h2 h3
  have lemwf := translate_IC_wf_sound wf h1
  rcases lemwf with ⟨lemwf, loop_pred⟩
  have lem1 := translate_IC_lookup_openm wf h1 h2
  have lem2 := translate_IC_query lemwf h1 h3
  cases lem1
  case _ lem1 =>
    rcases lem1 with ⟨cls, mthTy, lem1⟩
    replace oe := @oe x na nb nc Ks1 Ks2 Ts R q cls mthTy lem1 lem2
    rcases oe with ⟨i, n, cls_name, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths, oe1, j, oe2⟩
    cases oe2
    case _ p oe2 =>
      apply translate_IC_indexing_inst_fds (i := i)  wf h1 oe1
      exists j; exists p
    case _ oe2 =>
      cases oe2
      case _ oe2 => apply translate_IC_indexing_inst_scs (i := i) wf h1 oe1 oe2
      case _ oe2 => apply translate_IC_indexing_inst_mths (i := i) wf h1 oe1 oe2
  case _ =>
    simp [EnvHasLoop] at loop_pred
    subst x;
    rcases loop_pred with ⟨loop_om, i, loop_inst⟩
    exists i; exists (openm! "loop" #(t#0) #() #().to);
    simp [h2] at loop_om;
    rcases loop_om with ⟨e1, e2⟩
    subst e1; simp at e2; rcases e2 with ⟨e1, e2⟩
    subst e1; rcases e2 with ⟨e1, e2⟩
    subst e1; simp at e2; rcases e2 with ⟨e1, e2⟩
    subst e1; rcases e2 with ⟨e1, e2⟩
    subst e1; simp at e2; rcases e2 with ⟨e1, e2⟩
    subst e1 e2
    simp; cases q; exists #(); constructor
    apply loop_inst; constructor


end Translation.IC
