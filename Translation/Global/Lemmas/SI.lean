import Translation.Global
import Surface.Global
import Core.Global
import Surface.Typing
import Intermediate.Typing
import Core.Typing

import Core.Metatheory.Global
import Translation.Term.Lemmas

import Lilac
open Lilac

namespace Translation.SI

theorem mk_fd_openm_shape :
  Surface.mk_fd_om cls params dets dms = spTy  ->
  ∃ T1 T2 : Core.Ty, spTy.2.2.2.2.1 = 2 ∧ spTy.2.2.2.2.2.1 ≍ #(T1, T2) ∧ (∃ tys1, T1.spine = some (cls, tys1)) ∧ (∃ tys2, T2.spine = some (cls, tys2))
:= by
  intro h;
  simp [Surface.mk_fd_om] at h
  subst spTy; simp;
  simp [Core.Ty.mkApps_nats_ren];
  apply And.intro
  · constructor
    · simp [Core.Ty.mkApps_nats_spine]; rfl
  · constructor;
    · simp [Core.Ty.mkApps_nats]; sorry
    · sorry

  -- apply And.intro;
  -- · apply And.intro;
  --   rfl; rfl;
  -- · simp [Core.Ty.mkApps_nats_spine]

theorem mk_mth_openm_shape :
  Surface.mk_method_om cls params R = spTy  ->
  ∃ T1: Core.Ty, spTy.2.2.2.2.1 = 1 ∧ spTy.2.2.2.2.2.1 ≍ #(T1) ∧ (∃ tys1, T1.spine = some (cls, tys1))
:= by
  intro h;
  simp [Surface.mk_method_om] at h
  subst spTy; simp;
  simp [Core.Ty.mkApps_nats_spine]

theorem mk_supercls_openm_shape :
  Surface.mk_superclass_om cls params SC sc_params = spTy  ->
  ∃ T1: Core.Ty, spTy.2.2.2.2.1 = 1 ∧ spTy.2.2.2.2.2.1 ≍ #(T1) ∧ (∃ tys1, T1.spine = some (cls, tys1))
:= by
  intro h;
  simp [Surface.mk_superclass_om] at h
  subst spTy; simp;
  simp [Core.Ty.mkApps_nats_spine]


theorem mk_inst_mth_SI_shape {Γ' : Intermediate.GlobalEnv} :
  mk_inst_mth_SI Γ' C iname τ tm = .ok i ->
  ∃ (pat : Core.Pattern 1) , i = ⟨1, pat, tm⟩ ∧ τ.2.2.2.2.1 = 1 ∧ τ.2.2.1 = 0 ∧
  ∃ (n : Nat) (v : Vec Core.Ty n) (na nb: Nat), pat = #(⟨iname, n, v, na, nb⟩)
:= by
  intro h
  unfold mk_inst_mth_SI at h; simp at h
  split at h
  case _ h =>
    split at h <;> try simp [pure, Except.pure, bind, Except.bind_eq_ok_iff] at h;
    rcases h with ⟨s, h1, b, h2, a1, b1, h3⟩;
    split at h3 <;> simp at h3
    subst i;
    case _ e =>
      rcases e with ⟨⟨e1, ⟨e2, e3⟩⟩, e4⟩; subst e1; subst e2; subst e3; subst e4; simp
  simp at h


theorem mk_inst_fd_SI_shape {Γ : Intermediate.GlobalEnv} :
  mk_inst_fd_SI Γ C iname mn τ = .ok is ->
  ∀ k, (hk : k < is.length) -> is[k].1 = mn ∧ is[k].2.1 = 2 ∧ τ.2.2.2.2.2.2.1 = 2
:= by
  intro h
  unfold mk_inst_fd_SI at h; simp at h
  split at h <;> try simp at h
  case _ h =>
    split at h <;> try simp [pure, Except.pure, bind, Except.bind_eq_ok_iff] at h;
    rcases h with ⟨s, h1, b, h2, a1, b1, h3⟩;
    rcases h3 with ⟨s', tys, h3, h4⟩
    split at h4 <;> try simp at h4
    simp; intro k hk; subst is; simp at hk;
    sorry




theorem mk_superclass_om_shape {n na nb nc : Nat} {Ks : Vec Core.Kind n}
  {Ks1 : Vec Core.Kind na} {As : Vec Core.Ty nc} {Ks2 : Vec Core.Kind nb} {tys : List (Fin n)} :
  Surface.mk_superclass_om cls Ks SC tys = ⟨na, Ks1, nb, Ks2, nc, As, R⟩ ->
  n = na ∧ Ks1 ≍ Ks ∧ nb = 0 ∧ nc = 1 ∧ As ≍ #((gt#cls).mkApps_nats (List.range Ks.length).reverse)
  ∧ R = (gt#SC).mkApps_nats tys
:=
  by
  intro h
  unfold Surface.mk_superclass_om at h
  simp at h
  rcases h with ⟨e1, e2⟩; subst e1; simp at e2; rcases e2 with ⟨e1, e2, e3⟩
  subst e1 e2; simp at e3; rcases e3 with ⟨e1, e2, e3⟩
  subst e1 e2; simp at e3; rcases e3 with ⟨e1, e2⟩; subst e1 e2
  simp; simp [List.flatMap, bind]

theorem mk_inst_mths_SI_shape {Γ' : Intermediate.GlobalEnv} :
  ts.length = mτs.length ->
  mk_inst_mths_SI Γ' C iname mτs ts = .ok insts ->
  ∀ i ∈ insts, ∃ (mn : String) (n na nb : Nat) (v : Vec Core.Ty n) (t : Surface.Term), i = ⟨mn, 1, #(⟨iname, n, v, na, nb⟩), t⟩
:= by
  intro h h2 p p_in_insts
  fun_induction mk_inst_mths_SI generalizing insts <;> simp [pure, Except.pure] at *
  subst h2; cases p_in_insts
  case _ mτs mn tm ts _ _ ih =>
  simp [bind, Except.bind_eq_ok_iff] at h2; rcases h2 with ⟨insts', h2, h3⟩
  split at h3 <;> try simp at h3
  case _ is h4 =>
  simp [Except.bind_eq_ok_iff] at h3
  rcases h3 with ⟨hi, h3, h4, h5, h6⟩
  subst insts
  cases p_in_insts
  case _ =>
    replace h5 := mk_inst_mth_SI_shape h5
    rcases h3 with ⟨pat, e1, e2, e3⟩
    grind
    grind
  case _ p_in_insts => apply ih h h2 p_in_insts

theorem mk_inst_mths_SI_length {Γ' : Intermediate.GlobalEnv} :
  mk_inst_mths_SI Γ' C iname mτs ts = .ok insts ->
  mτs.length = ts.length ∧ ts.length = insts.length
:= by
  intro h
  fun_induction mk_inst_mths_SI generalizing insts
  cases h; simp
  case _ mn τ mτs mn' t ts ih =>
    simp [bind, Except.bind_eq_ok_iff] at h
    rcases h with ⟨is, h1, h2⟩
    split at h2 <;> try simp at h2
    case _ e =>
    subst e; simp [Except.bind_eq_ok_iff] at h2; rcases h2 with ⟨na, pat, t, h3, h4⟩; cases h4;
    simp; apply ih h1
  cases h

theorem mk_inst_scs_SI_length {Γ : Intermediate.GlobalEnv} :
  mk_inst_scs_SI Γ C iname ts = .ok ts' ->
  ts.length = ts'.length
:= by
  intro h
  fun_induction mk_inst_scs_SI generalizing ts'
  cases h; simp
  case _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨_, h, h1⟩
    rcases h1 with ⟨p, h1, h2, h3⟩; cases h3
    simp; apply ih h

theorem mk_inst_sc_SI_shape :
  mk_inst_sc_SI Γ C iname spTy = Except.ok p ->
  ∃ (pat : Core.Pattern 1) , p = ⟨1, pat⟩ ∧
  ∃ (n : Nat) (v : Vec Core.Ty n) (na nb: Nat), pat = #(⟨iname, n, v, na, nb⟩)
:= by
  intro h
  simp [mk_inst_sc_SI] at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  simp [bind, Except.bind_eq_ok_iff] at h;
  rcases h with ⟨r_s, r_tys, h⟩; rcases h with ⟨h1, T_s, T_tys, h⟩
  rcases h with ⟨h2, h⟩; split at h <;> try simp at h
  cases h; simp


theorem mk_inst_scs_SI_shape :
  mk_inst_scs_SI Γ C iname scs_τs = .ok scs' ->
  ∀ i ∈ scs', ∃ (mn : String) (n na nb : Nat) (v : Vec Core.Ty n) , i = ⟨mn, 1, #(⟨iname, n, v, na, nb⟩)⟩
:= by
  intro h p p_in_insts
  fun_induction mk_inst_scs_SI generalizing scs' <;> simp [pure, Except.pure] at *
  cases p_in_insts; cases h; simp at h
  case _ mτs mn _ ih =>
  simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨scs', h2, h3⟩
  rcases h3 with ⟨p, h3, h4, h5⟩
  cases h5
  cases p_in_insts
  case _ =>
    replace h4 := mk_inst_sc_SI_shape h4
    grind
  case _ p_in_insts => apply ih h2 p_in_insts


theorem mk_inst_mths_SI_indexing2 {Γ' : Intermediate.GlobalEnv} :
  mk_inst_mths_SI Γ' C iname mτs ts  = .ok insts ->
  (∀ (k : Nat) i τ, insts[k]? = some i -> mτs[k]? = some τ ->
    (i.1 = τ.1 ∧ i.2.1 = τ.2.2.2.2.2.1))
:= by
  intro h k hk
  fun_induction mk_inst_mths_SI generalizing insts k
  intro k i τ; cases h; cases hk; cases i
  case _ mτs ts ih =>
    simp [bind, Except.bind_eq_ok_iff] at h;
    rcases h with ⟨is, h1, h2⟩
    split at h2 <;> try simp at h2
    case _ e =>
    subst e;
    simp [Except.bind_eq_ok_iff] at h2; rcases h2 with ⟨m_τs, h2, h3, h4, h5⟩; cases h5;
    cases k <;> simp at *
    replace h4 := mk_inst_mth_SI_shape h4;
    rcases h2 with ⟨pat, h2, e1, e2, h3⟩
    grind
    sorry
    sorry
  cases h

theorem mk_inst_scs_SI_indexing2 {Γ' : Intermediate.GlobalEnv} :
  mk_inst_scs_SI Γ' C iname mτs  = .ok insts ->
  (∀ (k : Nat) i τ, insts[k]? = some i -> mτs[k]? = some τ ->
    (i.1 = τ.1 ∧ i.2.1 = τ.2.2.2.2.2.1))
:= by
  intro h k inst τ h1 h2
  fun_induction mk_inst_scs_SI generalizing insts k inst τ
  cases h; cases inst; cases h1
  case _ mτs ts ih =>
    simp [bind, Except.bind_eq_ok_iff] at h;
    rcases h with ⟨is, h3, h4⟩
    rcases h4 with ⟨p, h4, h5, h6⟩; cases h6
    cases k <;> simp at *
    have lem := mk_inst_sc_SI_shape h5;
    subst inst τ
    · simp; unfold mk_inst_sc_SI at h5;
      split at h5 <;> try simp at h5
      simp;
      split at h5 <;> try simp at h5
      simp [bind, Except.bind_eq_ok_iff] at h5;
      rcases h5 with ⟨T_h, T_tys, h4⟩;
      rcases h4 with ⟨_, R_h, R_tys, h5, h6⟩
      split at h6 <;> try simp at h6
      cases h6; simp
    case _ k => apply ih h3 k; apply h1; apply h2


theorem mk_inst_mths_SI_indexing {Γ' : Intermediate.GlobalEnv} :
  (p : mk_inst_mths_SI Γ' C iname mτs ts  = .ok insts) ->
  (∀ k : Nat, (hi : k < mτs.length) ->
    (insts[k]'(by have lem := mk_inst_mths_SI_length p; grind)).1 = mτs[k].1 ∧
    (insts[k]'(by have lem := mk_inst_mths_SI_length p; grind)).2.1 = mτs[k].2.2.2.2.2.1)
:= by
  intro h k hk
  have l := mk_inst_mths_SI_length h
  have lem :=  mk_inst_mths_SI_indexing2 h k (insts[k]) (mτs[k]) (by grind) (by grind)
  apply lem

theorem mk_inst_scs_SI_indexing {Γ' : Intermediate.GlobalEnv} :
  (p : mk_inst_scs_SI Γ' C iname mτs  = .ok insts) ->
  (∀ k : Nat, (hi : k < mτs.length) ->
    (insts[k]'(by have lem := mk_inst_scs_SI_length p; grind)).1 = mτs[k].1 ∧
    (insts[k]'(by have lem := mk_inst_scs_SI_length p; grind)).2.1 = mτs[k].2.2.2.2.2.1)
:= by
  intro h k hk
  have l := mk_inst_scs_SI_length h
  have lem :=  mk_inst_scs_SI_indexing2 h k (insts[k]) (mτs[k]) (by grind) (by grind)
  apply lem


theorem mk_inst_fds_SI_indexing {Γ' : Intermediate.GlobalEnv} {fdτs : List (String × List (Fin n) × Fin n × Core.SpineTy)} {fds : List (String × (m : Nat) × Core.Pattern m)}:
  (p : mk_inst_fds_SI Γ' C iname fdτs  = .ok fds) ->
  (∀ k : Nat, (hi : k < fds.length) ->
    ∃ j : Nat, ∃ (hj : j < fdτs.length),
    ((List.map (λ x => (x.1, x.2.2.2)) fdτs)[j]'(by grind)).1 = fds[k].fst ∧
        Intermediate.spine_pattern_size ((List.map (fun x => (x.1, x.2.2.2)) fdτs)[j]'(by grind)).2 = fds[k].snd.fst

)
:= by
  intro h k hk
  fun_induction mk_inst_fds_SI generalizing fds k
  · cases h; cases hk
  · case _ mn hd tl ih =>
    simp [bind, Except.bind_eq_ok_iff] at h
    rcases h with ⟨fds', h1, fds, h3, h4⟩; cases h4
    cases Nat.decLt k fds.length
    case _ hk =>
      replace ih := ih h1 (k - fds.length) (by grind);
      rcases ih with ⟨j, hj, ih⟩
      exists j + 1; simp; simp [List.getElem_append_right (as := fds) (bs := fds') (i := k) (h₁ := by grind)]; exists hj
      grind
    case _ hk =>
      exists 0; simp; simp [List.getElem_append_left hk];
      replace h1 := mk_inst_fd_SI_shape h3 k hk;
      rcases h1 with ⟨pat, h1⟩
      grind

theorem mk_inst_fd_SI_exhaustive {Γ : Intermediate.GlobalEnv} (wf : ⊢ Γ) :
  mk_inst_fd_SI
    (.cons (Intermediate.Global.instDecl ⟨iname, cls_name, na', nb', nc', Ks1', Ks2', As', [], [], []⟩) Γ) C iname mn ⟨dms, det, spTy⟩ = .ok is ->
  Intermediate.lookup mn Γ = Intermediate.Entry.openm mn cls_name .funDep spTy ->
  (qs1 = iname ∨ qs2 = iname) ->
  Intermediate.Query
    (Intermediate.Global.instDecl ⟨iname, cls_name, na', nb', nc', Ks1', Ks2', As',fds', scs',mths'⟩ :: Γ) Core.DataConst.opn #(qs1, qs2) #(T1, T2) ->
  T1.spine = some (cls_name, tys1) ->
  T2.spine = some (cls_name, tys2) ->
  ∃ i : Nat, ∃ p1 p2, is[i]? = some ⟨mn, 2, #(⟨qs1, p1⟩, ⟨qs2, p2⟩)⟩
:= by intro h1 h2 h3 h4 h5 h6
      unfold mk_inst_fd_SI at h1
      split at h1 <;> try simp at h1
      case _ fd_τs _ _ _ _ _ _ _ e =>
      simp at e; rcases e with ⟨e1, e2, e3⟩; subst e1 e2 e3;
      simp [Intermediate.lookup] at h1
      simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨s1, tys1, h6, h7⟩
      simp [Option.toTM_some_eq_ok_iff] at h6; simp [Core.Ty.mkApps_nats_spine] at h6; rcases h6 with ⟨e1, e2⟩; subst e1 e2
      rcases h7 with ⟨s1, tys1, h7, h8⟩;
      simp [Option.toTM_some_eq_ok_iff] at h7;
      rcases h8 with ⟨s2, tys2, h8, h9⟩
      simp [Option.toTM_some_eq_ok_iff] at h8
      split at h9 <;> try simp at h9
      case _ e =>
      rcases e with ⟨⟨e1, e2⟩, e3⟩; subst e1 e2 e3
      cases h9
      have lem := Intermediate.lookup_fundep_openm_shape wf h2
      rcases lem with ⟨e1, e2, T1, T2, tys1, tys2, e4, e5, e6⟩
      simp at e4; rcases e4 with ⟨e1, e2⟩; subst e1 e2
      cases h3
      case _ h =>
        subst h
        cases h4; case _ h4 h7 =>
        cases h7; case _ h7 h8 =>
        clear h8
        cases decEq qs1 qs2
        case _ h =>
          -- qs1 ≠ qs2
          have e : (qs2 = qs1) = False := by grind
          replace h7 := Intermediate.lookup_ctor?_strengthen_inst h7 h
          have lem := Intermediate.get_all_odata_exhaustive h7 h6
          rcases lem with ⟨j, n1, n2, lem⟩; exists j + 1
          have lem' := lem
          simp [List.getElem?_eq_some_iff] at lem'; rcases lem' with ⟨hi, lem⟩
          simp [List.getElem?_cons_succ]
          generalize z1def : (Intermediate.get_all_odata cls_name Γ).map _ = z1 at *
          have zlen : z1.length = (Intermediate.get_all_odata cls_name Γ).length := by grind
          have hi' : j < z1.length := by grind
          simp [List.getElem?_append_left hi', List.getElem?_eq_some_iff];
          simp [<-z1def, lem]; apply And.intro; grind; sorry
        case _ e =>  -- qs1 = qs2
          subst e; exists 0; simp
      case _ h =>
        subst h
        cases h4; case _ h4 h7 =>
        cases h7; case _ h7 h8 =>
        clear h8
        cases decEq qs1 qs2
        case _ ne =>
          have e : (qs2 = qs1) = False := by grind
          replace h4 := Intermediate.lookup_ctor?_strengthen_inst h4 (by grind)
          have lem := Intermediate.get_all_odata_exhaustive h4 h5
          generalize z1def : (Intermediate.get_all_odata cls_name Γ).map _ = z1 at *
          rcases lem with ⟨j, n1, n2, lem⟩; exists j + z1.length + 1
          have lem' := lem
          simp [List.getElem?_eq_some_iff] at lem'; rcases lem' with ⟨hi, lem⟩
          simp [List.getElem?_cons_succ]
          have zlen : z1.length = (Intermediate.get_all_odata cls_name Γ).length := by grind
          have hi' : z1.length ≤ (j + z1.length) := by grind
          simp [List.getElem?_append_right hi', List.getElem?_eq_some_iff, lem]
          apply And.intro; grind; sorry
        case _ e => subst e; exists 0; simp

theorem mk_inst_fds_SI_exhaustive {Γ : Intermediate.GlobalEnv} {fdτs : List (String × List (Fin na') × Fin na' × Core.SpineTy)} (wf : ⊢ Γ):
  mk_inst_fds_SI
    (.cons (Intermediate.Global.instDecl ⟨iname, cls_name, na', nb', nc', Ks1', Ks2', As', [], [], []⟩) Γ) cls_name iname fdτs = .ok fds' ->
  (∀ j, (hj : j < fdτs.length) -> Intermediate.lookup fdτs[j].1 Γ = Intermediate.Entry.openm fdτs[j].1 cls_name .funDep fdτs[j].2.2.2) ->
  T1.spine = some (cls_name, tys1) ->
  T2.spine = some (cls_name, tys2) ->
  Intermediate.Query
    (Intermediate.Global.instDecl ⟨iname, cls_name, na', nb', nc', Ks1', Ks2', As', [], [], []⟩ :: Γ) Core.DataConst.opn #(qs1, qs2) #(T1, T2) ->
  (qs1 = iname ∨ qs2 = iname) ->
  ∀ j, (hj : j < fdτs.length) -> ∃ i : Nat, ∃ (hi: i < fds'.length), ∃ p1 p2, fds'[i] = ⟨fdτs[j].1, 2, #(⟨qs1, p1⟩, ⟨qs2, p2⟩)⟩
:= by
  intro h1 lki h2 h3 h4 h5
  fun_induction mk_inst_fds_SI generalizing fds'
  case _ => intro j hj; simp at hj
  case _ ih =>
  simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨fds', h1, h6⟩
  rcases h6 with ⟨fds'', h6, h7⟩
  cases h7
  intro j hj; cases j
  case zero =>
    replace lki := lki 0 (by simp); simp at lki
    have lem := mk_inst_fd_SI_exhaustive wf h6 lki h5 h4 h2 h3
    simp; rcases lem with ⟨i, p1, p2, lem⟩; exists i;
    simp [List.getElem?_eq_some_iff] at lem; rcases lem with ⟨hi, lem⟩
    sorry -- constructor; exists p1; exists p2; simp [List.getElem_append_left hi]; apply lem; grind
  case succ j =>
    replace ih := ih h1 (by intro j' hj'; apply lki (j' + 1) (by grind)) j (by grind)
    rcases ih with ⟨i, ih⟩
    exists (fds''.length + i);
    rcases ih with ⟨hi, p1, p2, ih⟩
    constructor
    simp; sorry -- exists p1; exists p2; grind; grind
    grind

set_option maxHeartbeats 7000000
theorem lookup_SI_odata {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv}
  {n : Nat} {K : Vec Core.Kind n}
  {fds : List (String × List (Fin n) × Fin n)} {scs : List (String × String × List (Fin n))} {mτs : List (String × Core.SpineTy) }:
  translate_SI G = Except.ok G' ->
  Surface.lookup cls G = Surface.Entry.odata (n := n) cls K fds scs mτs ->
  ∃ (fds' : List (String × List (Fin n) × Fin n × Core.SpineTy)),
    ∃ scs' mτs', Intermediate.lookup cls G' = Intermediate.Entry.odata (n := n) cls K fds' scs' mτs'
:= by
  intro h1 h2
  fun_induction translate_SI generalizing G' <;> simp [Surface.lookup, pure] at h2
  case _ s _ _ _ ih => -- data
    simp [bind] at h1;
    split at h2
    · subst cls; simp at h2
    · simp [Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩;
      split at h3 <;> try simp at *
      case _ e =>
        replace e : (cls = s) = False := by grind
        cases h3; simp [Intermediate.lookup, e];
        replace h2 := Vec.foldr_or h2
        cases h2;
        case _ h => rcases h with ⟨i, h⟩; simp at h
        case _ ctors _ _ h =>
          replace ih := ih h1 h.2; rcases ih with ⟨mτs', ih⟩
          rcases h with ⟨h1, h2⟩
          exists mτs';
          simp [Vec.foldr_or_val_some]
          apply And.intro
          · apply ih
          · intro i h;
            generalize zdef : Vec.map (fun y => if cls = y.1.fst
              then some (Surface.Entry.ctor y.1.fst y.snd y.1.snd) else none) ctors.zipIdx = z at *
            have lem : z[i] = z[i] := rfl
            conv at lem =>
              lhs
              rw[<-zdef]
            simp [h] at lem; replace h1 := h1 z[i] (by simp [Vec.getElem_mem]); simp [<-lem] at h1
  case _ s _ _ _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h1;
    split at h2
    subst cls; simp at h2
    rcases h1 with ⟨Γ', h1, h3⟩; split at h3 <;> simp [pure, Except.pure] at *
    subst G';
    have e : (cls = s) = False := by grind
    simp [Intermediate.lookup, e];
    apply ih h1 h2

  case _ s Ks fds scs mτs _ ih =>
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h2 <;> simp at *
    subst cls; split at h3;
    · split at h3 <;> try simp at h3
      cases h3; simp [Intermediate.lookup];
      rcases h2 with ⟨e1, e2, e3, e4, e5, e6⟩; subst e1; simp at e3; subst e3; simp at e4; subst e4; simp at e5; subst e5; subst e6; simp
    · simp at h3
    split at h2 <;> try simp at h2
    case _ h4 =>
    split at h2 <;> try simp at h2
    case _ h5 =>
    split at h3 <;> simp at h3
    rcases h3 with ⟨h6, h7⟩; cases h6
    have e : (cls = s) = False := by grind
    simp [Intermediate.lookup, e]
    simp at h4 h5
    split at h2
    case _ h3 => simp [List.find?_eq_some_iff_getElem] at h2
    case _ h3 =>
      simp at h3
      replace ih := ih h1 h2
      split
      · split
        · split
          case _ => apply ih
          case _ i h7 =>
            simp [List.findIdx?_eq_some_iff_getElem] at h7;
            rcases h7 with ⟨hi, h7, h8⟩; exfalso
            replace h3 := h3 (fds[i].2.1) (fds[i].2.2); simp [h7] at h5; grind
        case _ i h7 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h7;
        rcases h7 with ⟨hi, h7, h8⟩; exfalso
        replace h5 := h5 (scs[i].2.1) (scs[i].2.2); simp [h7] at h5 -- grind
      · case _ i h7 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h7;
        rcases h7 with ⟨hi, h7, h8⟩; exfalso
        replace h4:= h4 mτs[i].2.1; simp [h7] at h4; grind
  case _ iname _ _ _ _ _ _ _ _ _ ih => -- inst
    split at h2 <;> try simp at h2
    have e : (cls = iname) = False := by grind
    simp [bind, Except.bind_eq_ok_iff] at h1
    rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> try simp at h3
    case _ lkiname =>
    simp [Except.bind_eq_ok_iff] at h3
    rcases h3 with ⟨cls', h3, h4⟩
    split at h4 <;> try simp at h4
    case _ h5 =>
    split at h4 <;> try simp at h4
    case _ h6 =>
    simp [Except.bind_eq_ok_iff] at h4; rcases h4 with ⟨mths', h4, h5⟩
    split at h5 <;> try simp at h5
    rcases h5 with ⟨_, scs', h6⟩
    rcases h6 with ⟨_, fds', h7⟩; cases h7
    rcases h6 with ⟨e1, e2⟩; subst e1
    have e : (cls = iname) = False := by grind
    simp [Intermediate.lookup, e]
    apply ih h1 h2


theorem lookup_SI_data {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv}
  {K : Core.Kind} :
  translate_SI G = .ok G' ->
  Surface.lookup x G = Surface.Entry.data x K ctors ->
  Intermediate.lookup x G' = Intermediate.Entry.data x K ctors
:= by
  intro h1 h2
  fun_induction translate_SI generalizing G' <;> simp [Surface.lookup, pure] at h2
  case _ s _ _ _ ih => -- data
    split at h2 <;> simp at *
    rcases h2 with ⟨e1, e2, e3, e4⟩; subst e1; subst e2; subst e3; subst e4;
    · simp [bind, Except.bind_eq_ok_iff] at h1;
      rcases h1 with ⟨Γ', h1, h3⟩;
      split at h3 <;> try simp at *
      cases h3; simp [Intermediate.lookup]
    replace h2 := Vec.foldr_or h2;
    simp [bind, Except.bind_eq_ok_iff] at h1
    rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> try simp at *
    cases h3;
    have e : (x = s) = False := by grind
    simp [Intermediate.lookup, e]; cases h2
    case _ ctors _ _ _ h3 h2 =>
    replace ih := ih h1 h2;
    simp [Vec.foldr_or_val_some]
    apply And.intro;
    · apply ih
    · intro i h;
      generalize zdef : Vec.map (fun x_1 => if x = x_1.1.fst then some (Surface.Entry.ctor x_1.1.fst x_1.snd x_1.1.snd) else none)
          ctors.zipIdx = z at *
      have lem : z[i] = z[i] := rfl
      conv at lem =>
        lhs
        rw[<-zdef]
      simp [h] at lem; replace h3 := h3 z[i] (by simp [Vec.getElem_mem]); simp [<-lem] at h3
  case _ s _ _ _ ih => -- defn
    simp [bind, Except.bind_eq_ok_iff] at h1;
    split at h2
    subst s; simp at h2
    rcases h1 with ⟨Γ', h1, h3⟩; split at h3 <;> simp [pure, Except.pure] at *
    subst G';
    have e : (x = s) = False := by grind
    simp [Intermediate.lookup, e];
    apply ih h1 h2

  case _ s _ fτs sτs mτs _ ih => -- classDecl
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> try simp at h3
    rcases h3 with ⟨e1, h3⟩; cases e1
    split at h2 <;> simp at *
    split at h2 <;> simp at *
    case _ c1 =>
    split at h2 <;> simp at *
    case _ c2 =>
    split at h2 <;> simp at *
    case _ c3 =>
    have e : (x = s) = False := by grind
    simp [Intermediate.lookup, e]
    split
    case _ =>
      split
      case _ =>
        split
        case _ => apply ih h1 h2
        case _ i h =>
          simp [List.findIdx?_eq_some_iff_getElem] at h
          rcases h with ⟨hi, h, _⟩
          replace c3 := c3 fτs[i].2.1 fτs[i].2.2; simp [h] at c2; exfalso; grind
      case _ i h =>
        simp [List.findIdx?_eq_some_iff_getElem] at h
        rcases h with ⟨hi, h, _⟩
        replace c2 := c2 sτs[i].2.1; simp [h] at c2; exfalso; grind
    case _ i h =>
      simp [List.findIdx?_eq_some_iff_getElem] at h
      rcases h with ⟨hi, h, _⟩
      replace c1 := c1 mτs[i].2.1; simp [h] at c1; exfalso; grind

  case _ iname _ _ _ _ _ _ _ _ _ ih =>
    split at h2 <;> simp at *
    have e : (x = iname) = False := by grind
    simp [bind, Except.bind_eq_ok_iff] at h1
    rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> simp at *
    case _ lkiname =>
    simp [Except.bind_eq_ok_iff] at h3
    rcases h3 with ⟨cls', h3, h4⟩
    split at h4 <;> try simp at *
    case _ cls' _ mτs lkcls2 =>
    split at h4 <;> try simp at *
    case _ e =>
    rcases e with ⟨e1, _⟩; subst e1
    simp [Except.bind_eq_ok_iff] at h4; rcases h4 with ⟨mths, h4, h5⟩
    split at h5 <;> try simp at *
    rcases h5 with ⟨scs, h5, h6⟩;
    rcases h6 with ⟨fds, h6, h7⟩
    cases h7
    have e : (x = iname) = False := by grind
    simp [Intermediate.lookup, e]
    apply ih h1 h2

theorem translate_SI_lookup_none {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} :
  translate_SI G = .ok G' ->
  Surface.lookup x G = none ->
  Intermediate.lookup x G' = none
:= by
  intro h1 h2
  fun_induction translate_SI generalizing G' x <;> simp [Surface.lookup, pure] at h2
  case _ => -- nil
    cases h1; simp [Intermediate.lookup]
  case _ Γ ih => -- data
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> simp at *
    split at h2 <;> try simp at *
    cases h3;
    simp[Vec.foldr_or_val_eq_none] at h2
    rcases h2 with ⟨h2, h3⟩;
    simp [Intermediate.lookup];
    split
    case _ e => subst e; contradiction
    simp [Vec.foldr_or_val_eq_none]
    apply And.intro
    apply ih h1 h2
    case _ ctors _ h4 h5 =>
      intro v v_in_vs
      replace v_in_vs := Vec.getElem_of_mem v_in_vs; rcases v_in_vs with ⟨i, v_in_vs⟩
      generalize zdef : Vec.map (fun x_1 => if x = x_1.1.fst then some (Surface.Entry.ctor x_1.1.fst x_1.snd x_1.1.snd) else none)
          ctors.zipIdx = z at *
      simp at v_in_vs; split at v_in_vs
      · case _ e =>
        subst v; exfalso;
        have lem : z[i] = z[i] := by rfl
        conv at lem =>
          lhs
          rw[<-zdef]
        simp [e] at lem; replace h3 := h3 z[i] (by simp [Vec.getElem_mem]); rw[h3] at lem; simp at lem
      · symm; apply v_in_vs

  case _ s _ _ _ ih => -- defn
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> try simp at *
    cases h3;
    simp [Intermediate.lookup]; split
    case _ e => subst e; simp at h2
    have e : (x = s) = False := by grind
    simp [e] at h2
    apply ih h1 h2

  case _ s _ fds scs mτs _ ih => -- odata
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h3 <;> try simp at *
    rcases h3 with ⟨h3, _⟩
    cases h3
    split at h2 <;> try simp at h2
    have e : (x = s) = False := by grind
    simp [Intermediate.lookup, e]
    split at h2 <;> try simp at h2
    case _ h3 =>
      simp at h3; sorry -- rcases h3 with ⟨spTy, h3⟩; exfalso; apply h2 x spTy h3 rfl
    case _ h3 =>
      split at h2
      case _ h4 =>
        simp at h4 h2;
        rcases h4 with ⟨z, b, h4⟩
        exfalso; apply h2 x z b h4 rfl
      case _ h4 =>
        split
        case _ h5 =>
          simp at h5
          split
          case _ h6 =>
            simp at h6
            split
            case _ h7 =>
              simp at h3 h4;
              split at h2
              case _ h8 =>
                simp at h8 h2 h7; rcases h8 with ⟨dms, det, h8⟩; replace h7 := h7 x dms det h8;
                contradiction
              case _ => simp at h7; apply ih h1 h2
            case _ i h8 =>
              split at h2
              case _ h9 =>
                simp [List.findIdx?_eq_some_iff_getElem] at h8 ; rcases h8 with ⟨hi, h8, _⟩
                split
                case _ h10 => simp at h9 h3 h4 h2; rcases h9 with ⟨dms, det, h9⟩; replace h2 := h2 x dms det h9; contradiction
                case _ h10 => simp at h10 h9 h3 h4 h2; grind
              · simp [List.findIdx?_eq_some_iff_getElem] at h8 ; rcases h8 with ⟨hi, h8, _⟩
                split
                case _ h9 =>
                  grind
                grind
          case _ h6 =>
            simp at h6;
            split
            case _ h7 =>
              simp [List.findIdx?_eq_some_iff_getElem] at h6;
              rcases h6 with ⟨hi, h6, h8⟩; simp at h7;
              split at h2
              case _ h => simp [h2] at h
              apply ih h1 h2
            case _ i _ y spTy h7 =>
              exfalso; simp at h4; simp at h7;
              rcases h7 with ⟨_, tys, h9, h10⟩; subst h10
              simp [List.findIdx?_eq_some_iff_getElem] at h6; rcases h6 with ⟨hi, h6, h9⟩
              sorry
              -- simp [<-List.getElem_eq_iff (h := hi)] at h8; simp [h8] at h6; subst h6
              -- apply h4 z tys; grind
        case _ i h5 =>
          simp at h3; simp at h4
          simp at h5; simp [List.findIdx?_eq_some_iff_getElem] at h5
          rcases h5 with ⟨hi, h5, h6⟩
          sorry -- replace h3 := h3 mτs[i].2.1; exfalso; apply h3; grind


  case _ ih => -- inst
    simp [bind, Except.bind_eq_ok_iff] at h1; rcases h1 with ⟨Γ', h1, h3⟩
    split at h2 <;> try simp at h2
    case _ lkiname =>
    split at h3 <;> try simp at h3
    case _ lkodata =>
    simp [Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨T, ⟨tys, h3⟩, h4⟩
    split at h4 <;> try simp at h4
    case _ e =>
    split at h4 <;> try simp at h4
    simp [Except.bind_eq_ok_iff] at h4; rcases h4 with ⟨imths, h4, h5⟩
    split at h5 <;> try simp at h5
    rcases h5 with ⟨scs', h5, h6⟩
    rcases h6 with ⟨fds', h6, h7⟩
    cases h7;
    simp [Intermediate.lookup]
    split
    · case _ e => subst e; exfalso; contradiction
    · apply ih h1 h2


theorem lookup_kind_SI_some {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (h : translate_SI G = .ok G') :
  Surface.lookup_kind G x = some K -> Intermediate.lookup_kind G' x = some K
:= by
  intro h1
  unfold Surface.lookup_kind at h1
  unfold Intermediate.lookup_kind
  generalize lki_def : Surface.lookup x G = lki at *
  generalize lkc_def : Intermediate.lookup x G' = lks at *
  cases lki <;> simp at *
  case _ v =>
  cases v <;> simp [Surface.Entry.kind] at *
  case data =>
    subst h1; have lem := Surface.lookup_name_agrees lki_def;
    simp [Surface.Entry.name] at lem; subst lem;
    have lem := lookup_SI_data h lki_def;
    cases lks <;> simp at *; rw[lkc_def] at lem; simp at lem
    rw[lkc_def] at lem; cases lem; simp [Intermediate.Entry.kind]
  case odata =>
    subst h1; have lem := Surface.lookup_name_agrees lki_def;
    simp [Surface.Entry.name] at lem; subst lem;
    have lem := lookup_SI_odata h lki_def;
    rcases lem with ⟨_, _, lem⟩
    cases lks <;> simp at *; rw[lkc_def] at lem; simp at lem
    rw[lkc_def] at lem; cases lem; simp [Intermediate.Entry.kind]
    case _ val => simp at val; simp [val, Core.Kind.mk_cls_kind]

theorem kinding_SI_transfer {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (h : translate_SI G = .ok G') :
  G&Δ ⊢s T : K ->  G'&Δ ⊢ T : K
| .var h1 => .var h1
| .global h1 =>.global (lookup_kind_SI_some h h1)
| .app h1 h2 => .app (kinding_SI_transfer h h1) (kinding_SI_transfer h h2)
| .arrow h1 h2 => .arrow (kinding_SI_transfer h h1) (kinding_SI_transfer h h2)
| .all h1 => .all (kinding_SI_transfer h h1)
| .eq h1 h2 => .eq (kinding_SI_transfer h h1) (kinding_SI_transfer h h2)

theorem lookup_is_data_SI_some {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (h : translate_SI G = .ok G') :
  Surface.is_data c G x -> Intermediate.is_data c G' x
:= by
  intro h1
  simp [Surface.is_data, Option.getD_eq_iff] at h1;
  rcases h1 with ⟨e, h2, h3⟩
  cases e <;> (simp [Surface.Entry.is_data] at * <;> cases c <;> simp at *)
  · simp [Intermediate.is_data, Option.getD_eq_iff];
    have lem := Surface.lookup_name_agrees h2; simp [Surface.Entry.name] at lem; subst x
    have lem := lookup_SI_data h h2; simp [lem,Intermediate.Entry.is_data]
  · simp [Intermediate.is_data, Option.getD_eq_iff];
    have lem := Surface.lookup_name_agrees h2; simp [Surface.Entry.name] at lem; subst x
    have lem := lookup_SI_odata h h2; rcases lem with ⟨_, _, _, lem⟩;
    simp [lem, Intermediate.Entry.is_data]


theorem Ty.data?_SI_transfer {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (h : translate_SI G = .ok G') (T : Core.Ty) :
  Surface.Ty.data? c G T -> Intermediate.Ty.data? c G' T
 := by
 intro h1; simp [Surface.Ty.data?] at h1; split at h1 <;> simp at *;
 case _ sp => simp [Intermediate.Ty.data?]; rw[sp]; simp; apply lookup_is_data_SI_some h h1

theorem spine_kinding_SI_transfer {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (h : translate_SI G = .ok G') (h' : (∀ T, test T -> test' T)):
  Surface.SpineKinding v x G test T ->
  Intermediate.SpineKinding v x G' test' T
| .valid h1 h2 h3 h4 h5 =>
  .valid h1
    (by intro i; have lem := h2 i;  apply kinding_SI_transfer h lem)
    (kinding_SI_transfer h h3)
    (by apply h' _ h4)
    (by intro e i; replace h5 := h5 e i; apply Ty.data?_SI_transfer h T.2.2.2.2.2.fst[i] h5)


theorem get_one {α : Type u} {a b : α} {v : Vec α 2} {i : Fin 2} (e1 : i = 1) (e2 : v = #(a, b)) : v[i] = b
  := by
  cases v; case _ v1 v2 =>
  simp at e2; rcases e2 with ⟨a, b⟩; rcases v2 with ⟨b, b⟩;
  simp at b; rcases b with ⟨e1, e2⟩; subst a; subst e1;
  cases i using Fin.cases
  simp at e1; case _ i =>
  simp; cases i using Fin.cases <;> try simp at e1
  case _ => simp
  case _ i => apply i.elim0


theorem SpineKinding.fundep_openm {mn : String} {dms : List (Fin kc)} {det : Fin kc} :
  Intermediate.SpineKinding Core.SpCtorVariant.openm mn
    (Intermediate.Global.classDecl { name := s, kcU := kc, kind := Ks, fds := [], scs := [], mths := [] } :: Γ')
    (fun x => true) (Surface.mk_fd_om s Ks dms det)
:= by
  apply Intermediate.SpineKinding.valid
  rfl
  simp; apply And.intro;
  · simp [Core.Ty.mkApps_nats_ren];
    sorry
  · have lem := get_one (i := 1) (v := #(((gt#s).mkApps_nats
            (List.range
                kc).reverse)⟨LeanSubst.Ren.add Core.Ty
            (Vec.from_list
                (List.map (fun x => x.fst)
                    (List.filter (fun x => !decide (∃ a, a ∈ dms ∧ ↑a = x.snd)) Ks.list.reverse.zipIdx)).reverse).fst⟩,
        (gt#s).mkApps_nats
          (List.foldr
              (fun x y =>
                if ∃ a, a ∈ dms ∧ ↑a = x then
                  (y.fst ++
                      [x +
                          (Vec.from_list
                              (List.map (fun x => x.fst)
                                  (List.filter (fun x => !decide (∃ a, a ∈ dms ∧ ↑a = x.snd))
                                    Ks.list.reverse.zipIdx)).reverse).fst],
                    y.snd.fst, y.snd.snd)
                else (y.fst ++ [y.snd.fst], y.snd.fst - 1, if x = ↑det then y.snd.fst else y.snd.snd))
              ([],
                (Vec.from_list
                      (List.map (fun x => x.fst)
                          (List.filter (fun x => !decide (∃ a, a ∈ dms ∧ ↑a = x.snd))
                            Ks.list.reverse.zipIdx)).reverse).fst -
                  1,
                0)
              (List.range kc)).fst)) rfl rfl
    rw[lem]
    sorry
  · simp; sorry
  · rfl
  · simp; apply And.intro
    · simp [Core.Ty.mkApps_nats_ren];
      simp [Intermediate.Ty.data?, Core.Ty.mkApps_nats_spine, Intermediate.is_data, Intermediate.lookup, Intermediate.Entry.is_data]
    · simp [Intermediate.Ty.data?, Intermediate.is_data, Intermediate.lookup, Core.Ty.mkApps_nats_ren]
      have lem := get_one (i := 1) (v := #((gt#s).mkApps_nats
            (List.map
                (fun x =>
                  x +
                    (Vec.from_list
                        (List.map (fun x => x.fst)
                            (List.filter (fun x => !decide (∃ a, a ∈ dms ∧ ↑a = x.snd))
                              Ks.list.reverse.zipIdx)).reverse).fst)
                (List.range kc)).reverse,
          (gt#s).mkApps_nats
            (List.foldr
                (fun x y =>
                  if ∃ a, a ∈ dms ∧ ↑a = x then
                    (y.fst ++
                        [x +
                            (Vec.from_list
                                (List.map (fun x => x.fst)
                                    (List.filter (fun x => !decide (∃ a, a ∈ dms ∧ ↑a = x.snd))
                                      Ks.list.reverse.zipIdx)).reverse).fst],
                      y.snd.fst, y.snd.snd)
                  else (y.fst ++ [y.snd.fst], y.snd.fst - 1, if x = ↑det then y.snd.fst else y.snd.snd))
                ([],
                  (Vec.from_list
                        (List.map (fun x => x.fst)
                            (List.filter (fun x => !decide (∃ a, a ∈ dms ∧ ↑a = x.snd))
                              Ks.list.reverse.zipIdx)).reverse).fst -
                    1,
                  0)
                (List.range kc)).fst)) rfl rfl
      rw[lem]; simp [Core.Ty.mkApps_nats_spine]
      clear lem;
      simp [Intermediate.Entry.is_data]



theorem translate_SI_wf_sound {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (wf : ⊢ G) :
  translate_SI G = .ok G' ->
  ⊢ G' := by
  intro h
  fun_induction translate_SI generalizing G' <;> simp [pure, Except.pure] at *
  case _ =>
    subst h; constructor
  case _ ctors _ ih =>
    cases wf; case _ wftl wfhd =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h⟩
    split at h <;> simp at h
    subst G'; case _ h =>
    rcases h with ⟨h2, h⟩;
    simp [Vec.all_eq_true] at h;
    cases wfhd; case _ x K Γ c1 c2 c3 =>
    constructor
    · apply Intermediate.GlobalWf.data
      · intro i y T h3; replace c3 := c3 i y T h3
        rcases c3 with ⟨c3a, c3b, c3c⟩;
        apply And.intro;
        have wfG : ⊢ (Surface.Global.data x K #() :: Γ) := by
          constructor; constructor; simp; simp; apply c1; apply wftl
        have lem := spine_kinding_SI_transfer (G' := Intermediate.Global.data ⟨x, K, ⟨0, #()⟩⟩ :: Γ')
                      (test' := Core.Ty.is_data x)
                      (by simp [translate_SI, bind, Except.bind_eq_ok_iff]; exists Γ';
                          apply And.intro; apply h1; split; simp [pure, Except.pure];
                          case _ e => rw[h2] at e; contradiction)
                      (by intro T h; apply h)
                      c3a
        apply lem
        apply And.intro; apply c3b; apply And.intro; apply c3c.1; apply translate_SI_lookup_none  h1 c3c.2
      · apply c2
      · apply And.intro; apply h2; apply c1.2
    · apply ih wftl h1
  case _ ih => -- defn
    cases wf; case _ wftl wfhd =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h⟩
    split at h <;> simp at h
    case _ h2 =>
      subst G'
      cases wfhd; case _ h4 h3 =>
      constructor
      · apply Intermediate.GlobalWf.defn
        apply kinding_SI_transfer h1 h3
        apply And.intro; apply h2; apply h4.2
      · apply ih wftl h1

  case _ kc s Ks fds scs mτs Γ ih =>  -- class decl
    cases wf; case _ wftl wfhd =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h2⟩
    split at h2 <;> try simp at h2;
    case _ h3 =>
    rcases h2 with ⟨h2, h4⟩; subst G'
    cases wfhd; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 =>
    constructor
    · apply Intermediate.GlobalWf.classDecl
      · apply And.intro; apply h3; apply c1.2
      · intro i j hi hj ne; simp; apply c9 i j (by grind) (by grind) ne
      · intro i j hi hj ne; simp; apply c5 i j (by grind) (by grind) ne
      · intro i j hi hj ne; simp; apply c2 i j (by grind) (by grind) ne
      · intro i j hi hj; simp; apply c13 i j (by grind) (by grind)
      · intro i j hi hj; simp; apply c12 i j (by grind) (by grind)
      · intro i j hi hj; simp; apply c8 i j (by grind) (by grind)
      · intro i hi; simp at c10; simp; replace c10 := c10 i (by simp at hi; apply hi)
        apply And.intro
        apply c10.1; apply And.intro; apply translate_SI_lookup_none h1 c10.2.1; apply c10.2.2
      · intro i hi; simp at hi; simp; replace c6 := c6 i hi;
        apply And.intro;
        apply c6.1; apply And.intro; apply translate_SI_lookup_none h1 c6.2.1; apply c6.2.2
      · intro i hi; simp; have lem := c4 i (by grind);
        apply And.intro; apply lem.1; apply And.intro; apply translate_SI_lookup_none h1 lem.2.1; apply lem.2.2
      · { intro i hi; have hi : i < mτs.length := by grind
          replace c11 := c11 i hi;
          rcases c11 with ⟨mn, R, j1, j2, j3⟩
          exists mn; simp;
          have lem1 : ⊢ ((Surface.Global.classDecl s Ks [] [] []) :: Γ) := by
            apply Surface.ListGlobalWf.cons
            · apply Surface.GlobalWf.classDecl; assumption; repeat simp
            · apply wftl
          have lem2 : translate_SI (Surface.Global.classDecl s Ks [] [] [] :: Γ) = .ok (Intermediate.Global.classDecl { name := s, kcU := kc, kind := Ks, fds := [], scs := [], mths := [] } :: Γ') := by
            simp [translate_SI, bind, Except.bind_eq_ok_iff]; exists Γ'; apply And.intro; apply h1
            simp [h3, pure, Except.pure]; simp [check_oms]
          generalize zdef : (mτs[i]).2 = z at *
          rcases z with ⟨k1, Ks1, k2, Ks2, k3, Ts, R⟩
          generalize mτdef : Surface.mk_method_om s Ks ⟨k1, (Ks1, ⟨k2, (Ks2, ⟨k3, (Ts, R)⟩)⟩)⟩ = mτ' at *
          unfold Surface.mk_method_om at mτdef; simp at mτdef;
          sorry
          -- exists mτ'.2.1; simp; apply And.intro;
          -- · simp [j1]
          -- · simp [j1] at zdef;
          --   rcases zdef with ⟨e1, e2⟩; subst e1; simp at e2;
          --   rcases e2 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
          --   rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3
          --   rcases e3 with ⟨e1, e2⟩; subst e1 e2;
          --   subst mτ';
          --   have lemwf' : ⊢ ((Intermediate.Global.classDecl ⟨s, kc, Ks, [], [], []⟩) :: Γ') := by
          --     apply Intermediate.ListGlobalWf.cons
          --     · apply Intermediate.GlobalWf.classDecl; apply And.intro; assumption; apply c1.2; repeat simp
          --     · apply ih wftl h1
          --   apply Intermediate.SpineKinding.valid
          --   · rfl;
          --   · simp; replace j3 := kinding_SI_transfer lem2 j3; apply j3
          --   · simp; replace j2 := kinding_SI_transfer h1 j2; apply j2.weaken_global lemwf'
          --   · rfl
          --   · simp [Intermediate.Ty.data?, Core.Ty.mkApps_nats_spine, Intermediate.is_data, Intermediate.lookup, Intermediate.Entry.is_data]

        }
      · intro i hi -- R T tys hi tsp tys_shape; simp;
        replace c11 := c11 i (by grind)-- mn R (by grind);
        rcases c11 with ⟨mn, R, c7a, c7b, c7c⟩; exists mn; exists R
        let tys_eq := ((List.range kc).reverse)
        let T_eq := (gt#s).mkApps_nats tys_eq
        exists T_eq; exists tys_eq.map (t#·)
        apply And.intro
        · simp [T_eq, Core.Ty.mkApps_nats_spine, tys_eq]
        · apply And.intro;
          · simp [tys_eq]
          · apply And.intro
            · simp; simp [c7a, Surface.mk_method_om, T_eq, tys_eq]; simp [Surface.spine_type_type, Core.Ty.genTy];
            · apply kinding_SI_transfer h1 c7b

      · intro i hi;
        generalize scsDef : List.map (fun x => (x.fst, Surface.mk_superclass_om s Ks x.2.fst x.2.snd)) scs = scs' at *

        have lem : (List.map (fun x => (x.fst, Surface.mk_superclass_om s Ks x.2.fst x.2.snd)) scs)[i]'(by grind) = scs'[i] := by
          unfold getElem; simp [scsDef]

        simp at lem;
        let scsi' := (scs'[i]'(by grind))
        have lemwf : ⊢ (Intermediate.Global.classDecl { name := s, kcU := kc, kind := Ks, fds := [], scs := [], mths := [] } :: Γ')
              := by apply Intermediate.ListGlobalWf.cons
                    apply Intermediate.GlobalWf.classDecl; apply And.intro; assumption; apply c1.2; repeat (simp)
                    apply ih wftl h1

        exists scsi'.1; exists scsi'.2
        apply And.intro
        · grind
        · simp [scsi', <-lem, Surface.mk_superclass_om]
          apply Intermediate.SpineKinding.valid (Δ := Ks.list.reverse)
          simp
          intro i; cases i using Fin.cases;
          · simp;
            have lem := Intermediate.Kinding.spine_lemma
                       (s := s) (K := ★) (G := Intermediate.Global.classDecl ⟨s, kc, Ks, [], [],[]⟩ :: Γ') (T := (gt#s).mkApps_nats (List.range kc).reverse) (Δ := Ks.list.reverse) (tys := (List.range kc).reverse.map (t#·))
            replace lem := lem (Core.Ty.mkApps_nats_spine s (List.range kc).reverse)
            simp [lem]
            exists kc; exists Ks
            apply And.intro
            · apply Intermediate.Kinding.global; simp [Intermediate.lookup_kind, Intermediate.lookup, Intermediate.Entry.kind]
            · apply And.intro
              · rfl
              intro i; apply Intermediate.Kinding.var;
              conv =>
                lhs
                simp [<-Vec.list_reverse];
              simp [List.getElem?_eq_some_iff];
              clear lem c1 c2 c3 c4 c5 c6 c7 c8 ih scsi'
              have lem : kc - 1 - ↑i < kc := by omega
              exists lem
              have lem : kc - 1 - (kc - 1 - ↑i) = i := by grind
              simp only [lem]; apply Vec.list_get
          · case _ i => apply i.elim0
          · replace c7 := c7 i (by grind)
            rcases c7 with ⟨mn, SC, scτ, c4a, c4b, c4c⟩; rw[c4a]
            simp;
            replace c4c := kinding_SI_transfer h1 c4c
            replace c4c := Intermediate.Kinding.weaken_global lemwf c4c
            apply c4c

          simp [Intermediate.Ty.data?, Core.Ty.mkApps_nats_spine]; replace c7 := c7 i (by grind); rcases c7 with ⟨mn, SC, τs, c4a, c4b, c4c⟩;
          simp [c4a]; have lem := lookup_is_data_SI_some h1 c4b;
          apply Intermediate.is_data_weaken lemwf lem
          simp; simp [Intermediate.Ty.data?, Core.Ty.mkApps_nats_spine, Intermediate.is_data, Intermediate.lookup, Intermediate.Entry.is_data]

      · intro i hi
        replace c7 := c7 i (by grind)
        rcases c7 with ⟨mn, SC, τs, c4a, c4b, c4c⟩
        let tys := (List.range kc).reverse
        let T := (gt#s).mkApps_nats tys
        let R := (gt#SC).mkApps_nats τs
        exists mn; exists R; exists T; exists tys.map (t#·); exists SC; exists τs
        apply And.intro
        simp [T, tys, Core.Ty.mkApps_nats_spine]
        apply And.intro;
        simp [tys]
        apply And.intro
        simp [R,Core.Ty.mkApps_nats_spine];
        simp [bind]; sorry
        apply And.intro
        simp [c4a]; simp [T, tys, Surface.mk_superclass_om, R]; sorry -- apply lookup_is_data_SI_some h1 c4b
        sorry -- apply kinding_SI_transfer h1 c4c
      · intro i hi;
        have hi' : i < fds.length := by grind
        exists fds[i].1; exists fds[i].2.1; exists fds[i].2.2
        simp;
        apply SpineKinding.fundep_openm

    · apply ih wftl h1

  case _ iname na Ks1 nb Ks2 nc As R ts _ ih => -- instance
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h1, h⟩
    split at h <;> try simp [Except.bind] at h
    case _ lki =>
    split at h <;> try simp at h
    case _ h1 =>
    split at h <;> try simp at h
    case _ cls_name cls_K fd_τs sc_τs m_τs h2 =>
    split at h <;> try simp at h
    case _ e =>
    rcases e with ⟨e1, e2⟩; subst e1;
    split at h <;> try simp at h
    case _ mths h3 =>
    split at h <;> try simp at h
    case _ scs' h4 =>
    split at h <;> try simp at h
    split at h <;> try simp at h
    case _ fds' h5 _ =>
    subst G'
    cases wf; case _ wftl wfhd =>
    cases wfhd;
    case _  cls_name m_τs' _ fd_τs' sc_τs' lks q1 e h6 =>
    simp [Option.toTM_some_eq_ok_iff, Core.Ty.mkApps_nats_spine] at h1;
    subst h1; simp at *
    have lem := lookup_SI_odata h1 lks
    simp [h2] at lem; rcases lem with ⟨e1, e2, _, e4⟩; subst e1; simp at e2; subst e2; simp at e4; subst e4
    apply Intermediate.ListGlobalWf.cons
    · apply Intermediate.GlobalWf.inst
      · apply And.intro; apply lki; grind
      · apply h2
      · have lem := spine_kinding_SI_transfer (test' := Intermediate.Ty.data? Core.DataConst.opn Γ') h1
                      (by intro T h; apply Ty.data?_SI_transfer h1 T h) q1
        apply lem
      · intro i hi;
        have lem3 := mk_inst_mths_SI_length h3; rcases lem3 with ⟨l1, l2⟩
        have lem2 := mk_inst_mths_SI_indexing h3 i (by grind)
        rcases lem2 with ⟨lem2, lem3⟩
        have l3 : i < m_τs.length := by grind
        apply And.intro; symm at lem2; apply lem2; simp[lem3]
      · intro i hi;
        have lem1 := mk_inst_scs_SI_length h4
        replace lem3 :=  mk_inst_scs_SI_indexing h4 i (by grind)
        apply And.intro; apply Eq.symm lem3.1; apply Eq.symm lem3.2
      · apply mk_inst_fds_SI_indexing h5
      · have lem3 := mk_inst_mths_SI_length h3; rcases lem3 with ⟨l1, l2⟩; grind;
      · have lem1 := mk_inst_scs_SI_length h4; apply lem1

    · apply ih wftl h1



set_option maxHeartbeats 7000000
theorem translate_SI_sound {G : Surface.GlobalEnv} {G' : Intermediate.GlobalEnv} (wf : ⊢ G) :
  translate_SI G = .ok G' ->
  Ω G'
:= by
  intro h
  have wf' := translate_SI_wf_sound wf h
  intro mn na nb nc Ks1 Ks2 Ts R qs _ _ h1 h2
  fun_induction translate_SI generalizing G' mn <;> simp [pure, Except.pure] at *
  · subst h; simp [Intermediate.lookup] at h1
  case _ ih => -- data
    cases wf; case _ wftl wfhd =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h3, h⟩
    split at h <;> simp at *
    subst G'
    cases wf'; case _ wftl' wfhd' =>
    simp [Intermediate.lookup] at h1;
    split at h1
    case _ e => subst e; simp at h1
    case _ e =>
      replace h1 := Vec.foldr_or h1
      cases h1
      case _ h1 => rcases h1 with ⟨i, h1⟩; simp at h1
      case _ h1 =>
        replace h2 := Intermediate.Query.opn_strengthen_ctor (by constructor; apply wfhd'; apply wftl') h2
        replace ih := @ih _ wftl h3 wftl' mn h1.2 h2
        rcases ih with ⟨i, n, cls, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths, ih⟩
        exists i + 1; exists n; exists cls; exists k1; exists k2; exists k3;
        exists Ks1; exists Ks2;
        exists tys; exists fds
        exists scs; exists mths
  case _ ih => -- defn decl
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h3, h⟩
    split at h <;> simp at *
    subst G'
    cases wf; case _ wftl wfhd =>
    cases wf'; case _ wftl' wfhd' =>
    simp [Intermediate.lookup] at h1;
    split at h1 <;> try simp at h1
    replace h2 := Intermediate.Query.opn_strengthen_defn (by constructor; apply wfhd'; apply wftl') h2
    replace ih := ih wftl h3 wftl' h1 h2
    rcases ih with ⟨i, n, cls, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths, ih⟩
    exists i + 1; exists n; exists cls; exists k1; exists k2; exists k3; exists Ks1; exists Ks2; exists tys; exists fds
    exists scs; exists mths
  case _ cls _ kc s Ks1 fds scs mτs _ ih => -- class Decl
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h3, h⟩
    split at h <;> simp at *
    rcases h with ⟨h, h4⟩
    subst G'
    replace h2 := Intermediate.Query.opn_strengthen_class wf' h2
    cases wf; case _ wftl wfhd =>
    cases wf'; case _ wftl' wfhd' =>
    cases wfhd'; case _ ci1 ci2 ci3 ci4 ci5 ci6 ci7 ci8 ci9 ci10 ci11 ci13 ci14 ci15 ci16 =>
    cases wfhd; case _ cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cs12 cs13 =>
    simp [Intermediate.lookup] at h1
    split at h1 <;> try simp at h1
    have ne1 : (mn = s) = False := by grind
    split at h1 <;> try simp at h1
    case _ h5 =>
      split at h1 <;> try simp at h1
      case _ h6 =>
        split at h1 <;> try simp at h1
        case _ h1 =>
          replace ih := ih wftl h3 wftl' h1 h2; rcases ih with ⟨i, ih⟩; exists i + 1
        case _ i h7 =>
          split at h1 <;> try simp at h1
          case _ => replace ih := ih wftl h3 wftl' h1 h2; rcases ih with ⟨i, ih⟩; exists i + 1
          case _ h8 =>
            rcases h1 with ⟨e1, e2, e3, e4⟩; subst e1 e2 e3 e4; simp at *;
            -- rcases h8 with ⟨_, _, _, e1, e2, e3, e4, e5⟩; subst e2 e3 e4
            -- simp [List.findIdx?_eq_some_iff_getElem] at h7
            -- rcases h7 with ⟨hi, h7, h8⟩
            -- subst h7; simp [List.getElem?_eq_some_iff] at e1
            -- rcases e1 with ⟨hi, e1⟩
            -- exfalso; clear ih
            -- replace e5 := mk_fd_openm_shape e5;
            -- simp at e5; rcases e5 with ⟨n, T1, T2, e1, e2, e3⟩
            -- subst nc; simp at e1; subst e1;
            -- rcases e2 with ⟨_, e2⟩; rcases e3 with ⟨_, e3⟩
            -- cases h2
            -- case _ q qs h2 _ =>
            -- simp [Intermediate.lookup_ctor?, e2] at h2
            -- generalize zdef : Intermediate.lookup q Γ' = z at *
            -- cases z <;> try simp at h2
            -- apply Intermediate.lookup_none_ctor? wftl' ci1.1 zdef h2
            sorry

      case _ i h6 =>
        split at h1 <;> try simp at h1
        · replace ih := ih wftl h3 wftl' h1 h2; rcases ih with ⟨i, ih⟩; exists i+1;
        case _ spTy h7 =>
          -- clear ci1 ci5 ci4 ci6 cs1 cs3 cs4 cs5 cs6 ih
          rcases h1 with ⟨e1, e2, e3⟩; subst e1; subst e2;
          simp [List.findIdx?_eq_some_iff_getElem] at h6
          rcases h6 with ⟨j, hj, lk⟩; subst hj;
          rcases spTy with ⟨na, Ks1, nb, Ks2, nc, As, R⟩; rcases e3 with ⟨e3a, e3b⟩; subst e3a
          simp at h7; rcases h7 with ⟨scname, SC, tys2, h7⟩; -- rcases h7 with ⟨h7, h8, h9⟩

          -- The point here is that Ts = #(T) and T is the class
          replace ci8 := ci8 i (by grind)
          rcases ci8 with ⟨mn, R, T, tys, SC, tys2, T_shape, tys_eq, R_shape, ci3a, ci3b, ci3c⟩;
          simp at e3b; rcases e3b with ⟨e, e3b⟩; subst e; simp at e3b; rcases e3b with ⟨e1, e2, e3b⟩; subst e1 e2;
          simp at e3b; rcases e3b with ⟨e1, e2, e3b⟩; subst e1; subst e2; simp at e3b; rcases e3b with ⟨e1, e2⟩; subst e1 e2
          simp [Surface.mk_superclass_om] at h7;
          rcases h7 with ⟨e1, e2⟩; subst e1; simp at e2;
          rcases e2 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3;
          rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3;
          rcases e3 with ⟨e1, e2, e3⟩; subst e1
          cases qs; cases h2; case _ h2 _ =>
          simp [Intermediate.lookup_ctor?, Core.Ty.mkApps_nats_spine] at h2;
          simp [Option.getD_eq_iff] at h2;
          rcases h2 with ⟨ent, h3, h4⟩;
          exfalso; apply Intermediate.lookup_none_ctor? wftl' _ h3 h4
          assumption

    case _ i h5 =>
      -- The point here is that Ts = #(T) and T is the class
      -- clear cs1 cs2 cs3 cs4 cs5 ci1 ci2 ci3 ci4 ci5 ci6;
      simp [List.findIdx?_eq_some_iff_getElem] at h5;
      rcases h5 with ⟨hi, h5, h6⟩
      split at h1 <;> try simp at h1
      case _ spTy h7 =>
        clear ih
        rcases h1 with ⟨e1, e2, e3, e4⟩; subst e1 e2 e3 e4;
        simp at h7; simp at *
        replace cs11 := cs11 i (by grind); rcases cs11 with ⟨mn, R, cs11a, cs11b, cs11c⟩
        replace ci14 := ci14 i (by grind)
        sorry
      --   rcases ci14 with ⟨mn', R', T', tys, T'_shape, tys_eq, ⟨ci11a, ci11b⟩, ci11c⟩
      --   simp [cs11a] at ci11a; subst mn'
      --   rw [cs11a] at ci11b; simp [Surface.mk_method_om] at ci11b;
      --   rcases ci11b with ⟨e1, e2⟩; subst e1 e2
      --   rcases h7 with ⟨a, b, h7a, h7b, h7c⟩; subst h7b
      --   simp [List.getElem?_eq_some_iff] at h7a; rcases h7a with ⟨hi, h7a⟩
      --   rw[cs11a] at h7a; simp at h7a; rcases h7a with ⟨e1, e2⟩; subst e1; subst b
      --   simp [Surface.mk_method_om] at h7c;
      --   -- rcases spTy with ⟨na', Ks1, nb', Ks2', nc', Ts', R'⟩
      --   rcases h7c with ⟨e1, h7c⟩; subst e1
      --   simp at h7c; rcases h7c with ⟨e1, e2, e3⟩; subst e1 e2;
      --   simp at e3; rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2
      --   simp at e3; rcases e3 with ⟨e1, e2⟩; simp [Surface.spine_type_type, Core.Ty.genTy] at e2; subst e1 e2
      --   cases qs; cases h2; case _ h2 _ =>
      --   simp [Intermediate.lookup_ctor?] at h2;
      --   rw[T'_shape] at h2
      --   simp [Option.getD_eq_iff] at h2;
      --   rcases h2 with ⟨ent, h3, h4⟩;
      --   exfalso; apply Intermediate.lookup_none_ctor? wftl' _ h3 h4
      --   assumption
      · replace ih := ih wftl h3 wftl' h1 h2; rcases ih with ⟨i, ih⟩; exists i+1

  case _ cls1 mthType iname na' Ks1' nb' Ks2' nc' As' R' ts _ ih => -- inst
    cases wf; case _ wftl wfhd =>
    cases wfhd; case _ lks q1 q2 q3 q4 =>
    simp [bind, Except.bind_eq_ok_iff] at h; rcases h with ⟨Γ', h, h3⟩
    split at h3
    · simp [Option.toTM] at h3
      · split at h3 <;> try simp at h3;
        simp [Except.bind_eq_ok_iff] at h3
        case _ cls_name cls_K fds_τs' _ scs_τs' mth_τs' k2' _ _ rsp =>
        simp [Except.bind_eq_ok_iff] at h3; rcases h3 with ⟨cls, ⟨tys, h3⟩, h4⟩; cases h3
        split at h4 <;> try simp at h4
        case _ na' cls_name cls_K fds_τs scs_τs mth_τs lki =>
        simp [Core.Ty.mkApps_nats_spine] at rsp; rcases rsp with ⟨e1, e2⟩; subst e1 e2
        split at h4 <;> try simp at h4
        case _ e =>
        rcases e with ⟨e1, mτs_len⟩; subst e1
        simp [Except.bind_eq_ok_iff] at h4
        rcases h4 with ⟨mths', h4, h5⟩
        rcases h5 with ⟨scs', h5, h6⟩
        rcases h6 with ⟨fds', h6, h7⟩
        have ts_len := mk_inst_mths_SI_length h4; rcases ts_len with ⟨_, ts_len⟩
        split at h7 <;> try simp at h7
        · subst G'
          cases wf'; case _ wftl' wfhd' =>
          cases wfhd'; case _ e K mτs''  scs_τs'' lki1 fds_τs'' lki2 _ _ _ _ _ _ =>
          simp [lki] at lki2; rcases lki2 with ⟨e1, e2, e3, e4, e5⟩
          subst e1 e2 e3
          simp [Intermediate.lookup] at h1
          split at h1 <;> try simp at h1
          cases mthType
          case isFalse.clsMth =>
            have lem := Intermediate.lookup_openm_shape wftl' h1
            rcases lem with ⟨e1, T, tys, e3⟩; subst e1; simp at e3
            rcases e3 with ⟨e1, e2, e3⟩; subst e1; -- simp at e1;-- subst e1
            cases qs; case _ q qs =>
            cases qs

            cases decEq q iname
            case _ e =>   -- q ≠ iname
              cases decEq cls1 cls_name
              case _ e' =>
                replace e' : cls_name ≠ cls1 := by grind
                replace e : q ≠ iname := by grind
                have lem1 := Intermediate.Query.strength_inst1 h2 e2 e
                replace ih := ih wftl h wftl' h1 lem1
                rcases ih with ⟨i, n, cls_name, k1, k2, k3, Ks1, Ks2, As, fds, scs, mths, ih⟩
                exists i + 1; exists n; exists cls_name; exists k1; exists k2; exists k3; exists Ks1; exists Ks2
                exists As; exists fds; exists scs; exists mths
              case _ e' => -- cls = cls2
                subst e'
                replace e : q ≠ iname := by grind
                have lem1 := Intermediate.Query.strength_inst1 h2 e2 e
                replace ih := ih wftl h wftl' h1 lem1
                rcases ih with ⟨i, n, cls_name, k1, k2, k3, Ks1, Ks2, As, fds, scs, mths, ih⟩
                exists i + 1; exists n; exists cls_name; exists k1; exists k2; exists k3; exists Ks1; exists Ks2
                exists As; exists fds; exists scs; exists mths
            case _ e => -- q = iname
              subst e
              cases decEq cls1 cls_name
              case _ e => -- cls1 ≠ cls_name
                exfalso
                cases h2; case _ h1 h2 =>
                simp [Intermediate.lookup_ctor?] at h1; rw[e2] at h1; split at h1 <;> simp at *
                simp [Intermediate.lookup, Intermediate.Entry.ctor?] at h1; case _ e =>
                rcases e with ⟨e1, e'⟩; subst e1; subst e'
                simp [Core.Ty.mkApps_nats_spine] at h1
                subst h1; contradiction
              case _ e => -- cls1 = cls_name
                subst e; clear ih
                have lem := mk_inst_mths_SI_shape (by grind) h4
                have lem1 := mk_inst_mths_SI_indexing h4
                have lem2 := Intermediate.lookup_openm_index_cls_mth wftl' h1 lki
                rcases lem2 with ⟨j, hj, lem2⟩; subst lem2
                replace lem1 := lem1 j hj
                rcases lem1 with ⟨lem1a, lem1b⟩
                replace lem := lem mths'[j] (by grind)
                rcases lem with ⟨mn', n, na, nb, v', t, lem⟩
                exists 0; exists q; exists cls1; exists na'; exists nb'; exists nc'; exists cls_K; exists Ks2';
                exists As'; exists fds'; exists scs'; exists mths'; simp
                apply Or.inr; apply Or.inr
                exists j; exists t;
                exists #((q, ⟨n, (v', na, nb)⟩));
                apply And.intro
                grind
                constructor; grind; simp; constructor

          case isFalse.supCls =>
            have lem := Intermediate.lookup_supcls_openm_shape wftl' h1
            rcases lem with ⟨e1, e2, e3⟩; subst e1 e2
            rcases e3 with ⟨T, tys, e1, e2, e3⟩; simp at e1; subst e1
            cases qs; case _ q qs =>
            cases qs
            cases decEq q iname
            case _ e =>   -- q ≠ iname
              cases decEq cls1 cls_name
              case _ e' =>
                replace e' : cls_name ≠ cls1 := by grind
                replace e : q ≠ iname := by grind
                have lem1 := Intermediate.Query.strength_inst1 h2 e2 e
                replace ih := ih wftl h wftl' h1 lem1
                rcases ih with ⟨i, n, cls_name, k1, k2, k3, Ks1, Ks2, As, fds, scs, mths, ih⟩
                exists i + 1; exists n; exists cls_name; exists k1; exists k2; exists k3; exists Ks1; exists Ks2
                exists As; exists fds; exists scs; exists mths
              case _ e' => -- cls = cls2
                subst e'
                replace e : q ≠ iname := by grind
                have lem1 := Intermediate.Query.strength_inst1 h2 e2 e
                replace ih := ih wftl h wftl' h1 lem1
                rcases ih with ⟨i, n, cls_name, k1, k2, k3, Ks1, Ks2, As, fds, scs, mths, ih⟩
                exists i + 1; exists n; exists cls_name; exists k1; exists k2; exists k3; exists Ks1; exists Ks2
                exists As; exists fds; exists scs; exists mths
            case _ e => -- q = iname
              subst e
              cases decEq cls1 cls_name
              case _ e => -- cls1 ≠ cls_name
                exfalso
                cases h2; case _ h1 h2 =>
                simp [Intermediate.lookup_ctor?] at h1; rw[e2] at h1; split at h1 <;> simp at *
                simp [Intermediate.lookup, Intermediate.Entry.ctor?] at h1; case _ e =>
                rcases e with ⟨e1, e'⟩; subst e1; subst e'
                have lem := Core.Ty.mkApps_nats_spine cls_name ((List.range na').map (·+ nb')).reverse
                simp [lem] at h1; cases h1; contradiction
              case _ e => -- cls1 = cls_name
                subst e; clear ih
                exists 0; exists q; exists cls1; exists na'; exists nb'; exists nc'; exists cls_K; exists Ks2';
                exists As'; exists fds'; exists scs'; exists mths'; simp
                have lem := mk_inst_scs_SI_shape h5
                have lem1 := mk_inst_scs_SI_indexing h5
                have lem2 := Intermediate.lookup_openm_index_supCls wftl' h1 lki
                rcases lem2 with ⟨j, hj, lem2⟩; subst lem2
                replace lem1 := lem1 j hj
                rcases lem1 with ⟨lem1a, lem1b⟩
                apply Or.inr; apply Or.inl
                exists j;
                replace lem := lem ((scs'[j]'(by grind))) (by grind); rcases lem with ⟨mn, n, na, nb, v, lem⟩
                exists #((q, ⟨n, (v, na, nb)⟩)); simp [List.getElem_eq_iff] at lem; simp [lem]
                apply And.intro
                grind
                constructor; grind; simp; constructor

          case isFalse.funDep =>
            have lem := Intermediate.lookup_fundep_openm_shape wftl' h1
            rcases lem with ⟨e1, e2, e3⟩; subst e1 e2
            rcases e3 with ⟨T1, T2, tys1, tys2, e1, e2, e3⟩; simp at e1; subst e1
            cases qs; case _ qs1 qs =>
            cases qs; case _ qs2 qs =>
            cases qs
            cases decEq qs1 iname <;> cases decEq qs2 iname
            case _ ne1 ne2 => -- qs1 ≠ iname, qs2 ≠ iname
                replace h2 := Intermediate.Query.strengthen_inst (cls2 := cls1) h2
                              (by intro i; cases i using Fin.cases
                                  case _ => simp; exists tys1
                                  case _ i =>
                                  simp; cases i using Fin.cases;
                                  case _ => simp; exists tys2
                                  case _ i => apply i.elim0)
                              (by intro i; cases i using Fin.cases;
                                  case _ => simp; apply ne1
                                  case _ i =>
                                  simp; cases i using Fin.cases;
                                  case _ => simp; apply ne2
                                  case _ i => apply i.elim0)
                have ih := ih wftl h wftl' h1 h2; rcases ih with ⟨i, ih⟩
                exists i+1;
            case _ ne1 e2' => -- qs1 ≠ iname, qs2 = iname
              cases decEq cls1 cls_name
              case _ =>
                exfalso; subst qs2; -- contradiction becuase of h2
                cases h2; case _ h2 =>
                cases h2; case _ h2 _ =>
                simp [Intermediate.lookup_ctor?, e3, Intermediate.lookup, Intermediate.Entry.ctor?, Core.Ty.mkApps_nats_spine] at h2;
                symm at h2; contradiction
              case _ e =>
                subst cls1
                exists 0; exists iname; exists cls_name; exists na'; exists nb'; exists nc';
                exists cls_K; exists Ks2'; exists As'; exists fds'; exists scs'; exists mths'
                simp; apply Or.inl;
                replace h1 := Intermediate.lookup_openm_index_funDep (mn := mn) wftl' h1 lki
                rcases h1 with ⟨i, hi, h1⟩
                replace h2 := Intermediate.Query.strengthen_om_inst h2
                have lem := mk_inst_fds_SI_exhaustive wftl' h6
                              (by apply Intermediate.lookup_openm_funDeps_in_cls wftl' lki)
                              e2 e3 h2 (Or.inr e2') i hi
                rcases lem with ⟨j, hj, p1, p2, lem⟩;
                exists j; exists #((qs1, p1), (qs2, p2))
                apply And.intro
                simp [<-h1.1]; simp [List.getElem?_eq_getElem hj]; apply lem
                apply VecTyping.cons; simp; exists p1.1; exists p1.2.1; exists p1.2.2.1; exists p1.2.2.2;
                apply VecTyping.cons; simp; exists p2.1; exists p2.2.1; exists p2.2.2.1; exists p2.2.2.2;
                apply VecTyping.nil

            case _ e1' ne2 => -- qs1 = iname, qs2 = iname
              cases decEq cls1 cls_name
              case _ =>
                exfalso; -- contradiction becuase of h2
                subst qs1; cases h2; case _ h2 _ =>
                simp [Intermediate.lookup_ctor?, e2, Intermediate.lookup, Intermediate.Entry.ctor?, Core.Ty.mkApps_nats_spine] at h2
                symm at h2; contradiction
              case _ e =>
                subst cls1
                exists 0; exists iname; exists cls_name; exists na'; exists nb'; exists nc';
                exists cls_K; exists Ks2'; exists As'; exists fds'; exists scs'; exists mths'
                simp; apply Or.inl;
                replace h1 := Intermediate.lookup_openm_index_funDep (mn := mn) wftl' h1 lki
                rcases h1 with ⟨i, hi, h1⟩
                replace h2 := Intermediate.Query.strengthen_om_inst h2
                have lem := mk_inst_fds_SI_exhaustive wftl' h6
                              (by apply Intermediate.lookup_openm_funDeps_in_cls wftl' lki)
                              e2 e3 h2 (Or.inl e1') i hi
                rcases lem with ⟨j, hj, p1, p2, lem⟩;
                exists j; exists #((qs1, p1), (qs2, p2))
                apply And.intro;
                simp [<-h1.1];simp [List.getElem?_eq_getElem hj]; apply lem
                apply VecTyping.cons; simp; exists p1.1; exists p1.2.1; exists p1.2.2.1; exists p1.2.2.2;
                apply VecTyping.cons; simp; exists p2.1; exists p2.2.1; exists p2.2.2.1; exists p2.2.2.2;
                apply VecTyping.nil
            case _ => -- qs1 = iname, qs2 = iname
              subst qs1 qs2
              cases decEq cls1 cls_name
              case _ =>
                exfalso; -- contradiction becuase of h2
                cases h2; case _ h2 _ =>
                simp [Intermediate.lookup_ctor?, e2, Intermediate.lookup, Intermediate.Entry.ctor?, Core.Ty.mkApps_nats_spine] at h2
                symm at h2; contradiction
              case _ e =>
                subst cls1
                exists 0; exists iname; exists cls_name; exists na'; exists nb'; exists nc';
                exists cls_K; exists Ks2'; exists As'; exists fds'; exists scs'; exists mths'
                simp; apply Or.inl;
                replace h1 := Intermediate.lookup_openm_index_funDep (mn := mn) wftl' h1 lki
                rcases h1 with ⟨i, hi, h1⟩
                replace h2 := Intermediate.Query.strengthen_om_inst h2
                have lem := mk_inst_fds_SI_exhaustive wftl' h6
                              (by apply Intermediate.lookup_openm_funDeps_in_cls wftl' lki)
                              e2 e3 h2 (by simp) i hi
                rcases lem with ⟨j, hj, p1, p2, lem⟩;
                exists j; exists #((iname, p1), (iname, p2))
                apply And.intro;
                simp [<-h1.1];simp [List.getElem?_eq_getElem hj]; apply lem
                apply VecTyping.cons; simp; exists p1.1; exists p1.2.1; exists p1.2.2.1; exists p1.2.2.2;
                apply VecTyping.cons; simp; exists p2.1; exists p2.2.1; exists p2.2.2.1; exists p2.2.2.2;
                apply VecTyping.nil

    · simp at h3

end Translation.SI
