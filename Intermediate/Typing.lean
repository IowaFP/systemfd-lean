import Intermediate.Global
import Core.Ty
import Surface.Term
import Core.Typing

import Lilac
open Lilac

namespace Intermediate


def Query (G : GlobalEnv) (c : Core.DataConst) (qs : Vec String m) (Ts : Vec Core.Ty m) : Prop :=
  VecTyping (lookup_ctor? G c · ·) qs Ts

inductive Kinding (G : List Intermediate.Global) : List Core.Kind -> Core.Ty -> Core.Kind -> Prop
| var :
  Δ[x]? = some K ->
  Kinding G Δ t#x K
| global :
  lookup_kind G x = some K ->
  Kinding G Δ gt#x K
| arrow :
  Kinding G Δ A ★ ->
  Kinding G Δ B ★ ->
  Kinding G Δ (A -:> B) ★
| all :
  Kinding G (K::Δ) P ★ ->
  Kinding G Δ (∀[K] P) ★
| app :
  Kinding G Δ f (A -:> B) ->
  Kinding G Δ a A ->
  Kinding G Δ (f • a) B
| eq :
  Kinding G Δ A K ->
  Kinding G Δ B K ->
  Kinding G Δ (A ~[K]~ B) ★

notation:170 G:170 "&" Δ:170 " ⊢ " A:170 " : " K:170 => Kinding G Δ A K

def Ty.data? (c : Core.DataConst) (G : List Global) (A : Core.Ty) : Bool :=
  match A.spine with
  | some (x, _) => is_data c G x
  | none => false


inductive SpineKinding (sv : Core.SpCtorVariant) (x : String) (G : GlobalEnv) (test : Core.Ty -> Bool) : Core.SpineTy -> Prop where
| valid {Ks1 : Vec Core.Kind m1} {Ks2 : Vec Core.Kind m2} {Ts : Vec _ n} :
  (Ks1.list ++ Ks2.list).reverse = Δ ->
  (∀ (i : Fin n), G&Δ ⊢ Ts[i] : ★) ->
  G&Δ ⊢ R : ★ ->
  test R ->
  (sv = .openm -> ∀ (i : Fin n), Intermediate.Ty.data? .opn G Ts[i]) ->
  SpineKinding sv x G test ⟨m1, Ks1, m2, Ks2, n, Ts, R⟩


@[simp, reducible] def method_pattern_size : String × (m : Nat) × Core.Pattern m × Surface.Term -> Nat := λ ⟨_, m, _, _⟩ => m
@[simp, reducible] def method_name : String × (m : Nat) × Core.Pattern m × Surface.Term -> String := λ ⟨s, _, _, _⟩ => s
@[simp, reducible] def spine_pattern_size : Core.SpineTy -> Nat := λ ⟨_, _, _, _, nc, _, _⟩ => nc


inductive GlobalWf : GlobalEnv -> Global -> Prop where
| data {G : GlobalEnv} {ctors : Vec (String × Core.SpineTy) n} :
  (∀ (i : Fin n) y T, ctors[i] = (y, T) ->
    SpineKinding (.data .cls) y ((.data ⟨x, K, ⟨0, #()⟩⟩)::G) (Core.Ty.is_data x) T
    ∧ x ≠ y ∧ y ≠ "loop"
    ∧ lookup y G = none) ->
  (∀ i j : Fin n, i ≠ j -> (ctors[i]).1 ≠ (ctors[j]).1) ->
  (lookup x G = none ∧ x ≠ "loop") ->
  GlobalWf G (.data ⟨x, K, ⟨n, ctors⟩⟩)

| defn {G : GlobalEnv} :
  G&[] ⊢ T : ★ ->
  lookup x G = none ∧ x ≠ "loop" ->
  GlobalWf G (.defn ⟨x, T, t⟩)

| classDecl {na : Nat} {Ks : Vec Core.Kind na}
  {fdτs : List (String × List (Fin na) × Fin na × Core.SpineTy)} {scτs : List (String × Core.SpineTy)} {mτs : List (String × Core.SpineTy)}:

  -- class name is unique
  lookup s G = none ∧ s ≠ "loop" ->
  -- method names are unique
  -- TODO: Should i be saying that none of the method names are also not "loop"?
  (∀ i j: Nat, (hi : i < mτs.length)  -> (hj : j < mτs.length)  -> i ≠ j -> mτs[i].1 ≠ mτs[j].1) ->
  (∀ i j: Nat, (hi : i < scτs.length) -> (hj : j < scτs.length) -> i ≠ j -> scτs[i].1 ≠ scτs[j].1) ->
  (∀ i j: Nat, (hi : i < fdτs.length) -> (hj : j < fdτs.length) -> i ≠ j -> fdτs[i].1 ≠ fdτs[j].1) ->

  (∀ i j: Nat, (hi : i < mτs.length)  -> (hj : j < scτs.length)          -> mτs[i].1 ≠ scτs[j].1) ->
  (∀ i j: Nat, (hi : i < mτs.length)  -> (hj : j < fdτs.length)          -> mτs[i].1 ≠ fdτs[j].1) ->
  (∀ i j: Nat, (hi : i < scτs.length)  -> (hj : j < fdτs.length)         -> scτs[i].1 ≠ fdτs[j].1) ->

  (∀ i : Nat,  (hi : i < mτs.length)                                     -> mτs[i].1 ≠ s ∧ lookup mτs[i].1 G = none ∧ mτs[i].1 ≠ "loop") ->
  (∀ i : Nat,  (hi : i < scτs.length)                                    -> scτs[i].1 ≠ s ∧ lookup scτs[i].1 G = none ∧ scτs[i].1 ≠ "loop") ->
  (∀ i : Nat,  (hi : i < fdτs.length)                                    -> fdτs[i].1 ≠ s ∧ lookup fdτs[i].1 G = none ∧ fdτs[i].1 ≠ "loop") ->

  -- class method shapes
  (∀ (i : Nat), (hi : i < mτs.length) ->
    ∃ mn τ, mτs[i] = (mn, τ) ∧
    SpineKinding Core.SpCtorVariant.openm mn (Intermediate.Global.classDecl ⟨s, na, Ks, [], [], []⟩ :: G) (λ _ => true) τ) ->

  (∀ (i : Nat), (hi : i < mτs.length) -> ∃ (mn : String) (R T : Core.Ty) (tys : List Core.Ty),
   (T.spine = .some (s, tys)) ∧
   (tys = ((List.range na).reverse.map (t#·))) ∧
   mτs[i] = (mn, ⟨na, Ks, 0, #(), 1, #(T), R⟩) ∧
    G&Ks.list.reverse ⊢ R : ★) ->


  (∀ (i : Nat), (hi : i < scτs.length) ->
    ∃ mn τ, scτs[i] = (mn, τ) ∧
    SpineKinding Core.SpCtorVariant.openm mn (.classDecl ⟨s, na, Ks, [], [], []⟩ :: G) (Ty.data? .opn (.classDecl ⟨s, na, Ks, [], [], []⟩ :: G)) τ) ->

  (∀ (i : Nat), (hi : i < scτs.length) -> ∃ (mn : String) (R T : Core.Ty) (tys : List Core.Ty) (SC : String) (tys2 : List (Fin na)),
   (T.spine = .some (s, tys)) ∧
   (tys = (List.range na).reverse.map (t#·)) ∧
   (R.spine = .some (SC, tys2.map (t#·))) ∧
     scτs[i] = (mn, ⟨na, Ks, 0, #(), 1, #(T), R⟩) ∧
     Intermediate.is_data .opn G SC ∧ G&Ks.list.reverse ⊢ R : ★) ->

  (∀ (i : Nat), (hi : i < fdτs.length) ->
    ∃ mn dms det τ, fdτs[i] = (mn, dms, det, τ) ∧
    SpineKinding Core.SpCtorVariant.openm mn (Intermediate.Global.classDecl ⟨s, na, Ks, [], [], []⟩ :: G) (λ _ => true) τ) ->

  GlobalWf G (.classDecl ⟨s, na, Ks, fdτs, scτs, mτs⟩)

| inst {n : Nat} {K : Vec Core.Kind n} {mτs : List (String × Core.SpineTy)}
       {scτs : List (String × Core.SpineTy)}
       {fdτs : List (String × List (Fin n) × Fin n × Core.SpineTy)}
       {mths_impl : List (String × (m : Nat) × Core.Pattern m × Surface.Term)}
       {scs_impl : List (String × (m : Nat) × Core.Pattern m)}
       {fds_impl : List (String × (m : Nat) × Core.Pattern m)} :
  lookup x G = none ∧ x ≠ "loop" ->
  lookup cls_name G = some (.odata cls_name K fdτs scτs mτs) ->

  SpineKinding (.data .opn) x G (Ty.data? .opn G) ⟨n, K, k2, Ks2, k3, As, (gt#cls_name).mkApps_nats ((List.range n).map (· + k2)).reverse⟩ ->

  (e1 : mτs.length = mths_impl.length) -> -- TODO: I think i'm being too strict here.
  (∀ i : Nat, (hi : i < mths_impl.length) ->
    ((mτs[i]).1 = mths_impl[i].1) ∧
    (spine_pattern_size (mτs[i]).2 = method_pattern_size (mths_impl[i]))) ->

  (e2 : scτs.length = scs_impl.length) ->
  (∀ i : Nat, (hi : i < scs_impl.length) ->
    ((scτs[i]).1 = scs_impl[i].1) ∧
    (spine_pattern_size (scτs[i]).2 = (scs_impl[i]).2.1)) ->

  (∀ (i : Nat) (hi : i < fds_impl.length),
    ∃ (j : Nat) (hj : j < fdτs.length),
      ((List.map (fun x => (x.fst, x.snd.snd.snd)) fdτs)[j]'(by grind)).fst = fds_impl[i].fst ∧
        Intermediate.spine_pattern_size ((List.map (fun x => (x.fst, x.snd.snd.snd)) fdτs)[j]'(by grind)).snd
          = fds_impl[i].snd.1) ->

  GlobalWf G (.instDecl ⟨x, cls_name, n, k2, k3, K, Ks2, As, fds_impl, scs_impl, mths_impl⟩)

inductive ListGlobalWf : List Global -> Prop where
| nil : ListGlobalWf []
| cons : GlobalWf G g -> ListGlobalWf G -> ListGlobalWf (g::G)

notation:175 "⊢ " G:175 => ListGlobalWf G


theorem GlobalWf.drop_lookup_unique {G : List Global} n :
  ⊢ G ->
  lookup x (G.drop n) = some t ->
  lookup x G = some t
:= by
  intro wf j
  induction wf generalizing n <;> try simp at *
  case nil => exact j
  case cons G j1 j2 wf ih =>
    cases n <;> simp at *
    case zero => exact j
    case succ n =>
      replace ih := ih n j
      cases j2
      case data n y K ctors j1 j2 j3 =>
        simp [lookup]; split
        case _ e => subst e; rw [ih] at j3; rcases j3 with ⟨j3, _⟩; injection j3
        case _ e =>
          simp [Vec.foldr_or_val_some]
          apply Or.inr; apply And.intro;
          apply ih; grind
      case classDecl cls na Ts fdτs scs mτs j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 =>
       simp [lookup]; split
       case _ e =>
         subst e; exfalso; simp[ih] at j7
       case _ =>
         split
         case _ =>
           split
           case _ =>
             split
             case _ => apply ih
             case _ i h =>
               split
               case _ h2 => apply ih
               case _ h2 =>
               simp [List.getElem?_eq_some_iff] at h2; rcases h2 with ⟨_, h2⟩
               simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨_, hi, h⟩
               rw[h2] at hi; simp at hi; subst hi;
               replace j10 := j10 i (by grind); simp [h2] at j10; simp [j10.2] at ih;
           case _ i h =>
           split
           case _ => apply ih
           case _ h2 =>
             simp [List.getElem?_eq_some_iff] at h2; rcases h2 with ⟨_, h2⟩
             simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨_, hi, h⟩
             rw[h2] at hi; simp at hi; subst hi;
             replace j9 := j9 i (by grind); simp [h2] at j9; simp [j9.2] at ih;
         case _ i hi =>
         split
         case _ h1 =>
           simp [List.getElem?_eq_some_iff] at h1; rcases h1 with ⟨h, h1⟩
           replace j8 := j8 i h; simp [h1] at j8
           simp [List.findIdx?_eq_some_iff_getElem] at hi; rcases hi with ⟨_, hi⟩
           simp [h1] at hi; simp; rcases hi with ⟨e, hi⟩; subst e; simp [j8.2] at ih
         case _ => apply ih
      case defn T b t' y j1 j2 =>
        simp [lookup]; split
        case _ e => subst e; rw [ih] at j2; simp at j2
        case _ e => exact ih
      case inst y T t' j1 j2 =>
        simp [lookup];
        split;
        case _ e => subst e; simp [ih] at t'
        apply ih


theorem lookup_weaken {G : GlobalEnv} (wf : ⊢ (g::G)) : lookup x G = some e -> lookup x (g::G) = some e := by
  intro h; apply GlobalWf.drop_lookup_unique 1 wf h

theorem lookup_kind_weaken {G : GlobalEnv} (wf : ⊢ (g::G))
  : lookup_kind G x = some K -> lookup_kind (g::G) x = some K
:= by
  intro h; simp_all [lookup_kind, Option.map]
  generalize zdef : lookup x G = z at *
  generalize wdef : lookup x (g::G) = w at *
  cases z; simp at h; case _ z =>
  cases w
  case _ =>
    simp_all
    replace zdef := lookup_weaken wf zdef
    rw [wdef] at zdef; cases zdef
  case _ w =>
    simp_all
    have lem := lookup_weaken wf zdef
    rw [wdef] at lem; cases lem; exact h



theorem Kinding.weaken_global {G : GlobalEnv} (wf : ⊢ (g::G)) : G&Δ ⊢ A : K -> (g::G)&Δ ⊢ A : K
| var h => var h
| global h => global $ lookup_kind_weaken wf h
| arrow j1 j2 => arrow (j1.weaken_global wf) (j2.weaken_global wf)
| all j1 => all (j1.weaken_global wf)
| app j1 j2 => app (j1.weaken_global wf) (j2.weaken_global wf)
| eq j1 j2 => eq (j1.weaken_global wf) (j2.weaken_global wf)


def OpenExhaustive (G : Intermediate.GlobalEnv) : Prop :=
  ∀ {x na nb nc} {Ks1 : Vec _ na} {Ks2 : Vec _ nb} {Ts : Vec _ nc} {R q} {cls} {mthTy},
  Intermediate.lookup x G = some (Intermediate.Entry.openm x cls mthTy ⟨na, Ks1, nb, Ks2, nc, Ts, R⟩) ->
  Intermediate.Query G .opn q Ts ->
  ∃ (i : Nat), ∃ n cls_name k1 k2 k3 Ks1 Ks2 tys fds scs mths, G[i]? = some (.instDecl ⟨n, cls_name, k1, k2, k3, Ks1, Ks2, tys, fds, scs, mths⟩)
    ∧ ((∃ (j : Nat), ∃ p, fds[j]? = some ⟨x, nc, p⟩ ∧ Core.Query.Match q p)
       ∨ (∃ (j : Nat), ∃ p, scs[j]? = some ⟨x, nc, p⟩ ∧ Core.Query.Match q p)
       ∨ (∃ (j : Nat), ∃ b p, mths[j]? = some ⟨x, nc, p, b⟩ ∧ Core.Query.Match q p))

notation:175 "Ω " G:175 => OpenExhaustive G


inductive EntryWf : Intermediate.GlobalEnv -> Entry -> Prop where
| data :
  lookup x G = some (.data x K ctors) ->
  EntryWf G (.data x K ctors)
| ctor z K (ctors : Vec _ n) (i : Fin n) :
  lookup z G = some (.data z K ctors) ->
  ctors[i] = (x, T) ->
  SpineKinding (.data .cls) x G (Core.Ty.is_data z) T ->
  lookup x G = some (.ctor x i T) ->
  EntryWf G (.ctor x i T)
| odata {n : Nat} {Ks1 : Vec Core.Kind n} {fdτs : List (String × List (Fin n) × Fin n × Core.SpineTy)}:
  lookup x G = some (.odata (n := n) x Ks1 fdτs scsτs mτs) ->
  EntryWf G (.odata (n := n) x Ks1 fdτs scsτs mτs)
| openm {n : Nat} {Ks1 : Vec Core.Kind n} {fdτs : List (String × List (Fin n) × Fin n × Core.SpineTy)} (x : String) (mthTy : OpenMethodType) (i : Nat) :
  lookup x G = some (.odata (n := n) x Ks1 fdτs scsτs mτs) ->
  ((mthTy = .funDep) -> (∃ dms det, fdτs[i]? = some (mn, dms, det, T)) -> SpineKinding .openm mn G (λ _ => true) T) -> -- TODO Fix me
  ((mthTy = .clsMth) -> mτs[i]? = some (mn, T) -> SpineKinding .openm mn G (λ _ => true) T) ->
  ((mthTy = .supCls) -> scsτs[i]? = some (mn, T) -> SpineKinding .openm mn G (Ty.data? .opn G) T) ->
  EntryWf G (.openm mn cls mthTy T)
| defn {G : Intermediate.GlobalEnv}:
  G&[] ⊢ T : ★ ->
  lookup x G = some (.defn x T t) ->
  EntryWf G (.defn x T t)
| octor :
  SpineKinding (.data .opn) x G (Ty.data? .opn G) T ->
  lookup x G = some (.octor x T) ->
  EntryWf G (.octor x T)


theorem lookup_weaken_ctors_vec
  : {v : Vec _ k} ->
    lookup x G = some e ->
    (∀ (i : Fin k), v[i] = none) ->
    v.foldr Option.or (lookup x G) = some e
:= by
  intro v lk h1
  simp [Vec.foldr_or_val_some];
  apply Or.inr; apply And.intro; apply lk; apply h1

theorem lookup_weaken_ctors (wf : ⊢ (Global.data ⟨y, K, n, ctors⟩ :: G)) (h : x ≠ y)
  : lookup x (Global.data ⟨y, K, 0, #()⟩ :: G) = some e ->
    lookup x (Global.data ⟨y, K, n, ctors⟩ :: G) = some e
:= by
  intro h
  simp [lookup]; simp [lookup] at h
  split; simp_all
  case _ h1 =>
    split at h; simp_all
    apply lookup_weaken_ctors_vec h
    intro i; simp; intro h2
    cases wf; case _ wf gwf =>
    cases gwf; case _ ctors q1 q2 q3 =>
    subst h2; grind


theorem lookup_weaken_cls_mth (wf : ⊢ (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G)) (h : x ≠ y)
  : lookup x (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) = some e ->
    lookup x (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) = some e
:= by
  intro h
  simp [lookup]; simp [lookup] at h
  split; simp_all
  case _ h1 =>
    split at h; simp_all
    cases wf; case _ wf =>
    cases wf; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    -- clear c1 c2 c4 c5 c6 c8 c9 c10
    split
    case _ h1 =>
      split
      case _ h2 =>
        split
        case _ => apply h
        case _ i h2 =>
          split
          case _ => apply h
          case _ h3 =>
            simp [List.findIdx?_eq_some_iff_getElem] at h2
            rcases h2 with ⟨hi, h2, h4⟩
            simp [List.getElem?_eq_some_iff] at h3; rcases h3 with ⟨_, h3⟩
            simp [h3] at h2; subst h2
            replace c3 := c3 i hi; simp [h3] at c3;
            simp [h] at c3
      case _ i h2 =>
        split
        case _ => apply h
        case _ =>
        exfalso; simp [List.findIdx?_eq_some_iff_getElem] at h2
        rcases h2 with ⟨hi, h2, h3⟩
        replace c6 := c6 i hi; rw[<-h2] at c6; rcases c6 with ⟨_, c6⟩
        simp [h] at c6
    case _ i h2 =>
       split
       case _ =>
         simp [List.findIdx?_eq_some_iff_getElem] at h2
         rcases h2 with ⟨hi, h2, h3⟩
         replace c11 := c11 i hi; rw[<-h2] at c11; rcases c11 with ⟨_, c11⟩
         simp [h] at c11
       case _ h =>
         simp [List.findIdx?_eq_some_iff_getElem] at h2;
         rcases h2 with ⟨hi, h2, h3⟩
         simp [List.getElem?_eq_getElem hi] at h


theorem is_data_weaken_ctors (wf : ⊢ (Global.data ⟨y, K, n, ctors⟩ :: G))
  : is_data c (Global.data ⟨y, K, 0, #()⟩ :: G) x -> is_data c (Global.data ⟨y, K, n, ctors⟩ :: G) x
:= by
  intro h; simp_all [is_data, Option.map]
  generalize zdef : lookup x (Global.data ⟨y, K, 0, #()⟩ :: G) = z at *
  cases z; simp_all; case _ e =>
  cases String.decEq x y
  case _ lem =>
    have lem := lookup_weaken_ctors wf lem zdef
    rw [lem]; simp_all
  case _ lem =>
    subst lem; simp_all [lookup, Entry.is_data]
    cases c <;> simp_all
    cases e <;> simp_all


theorem is_data_weaken_cls_mths (wf : ⊢ (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G))
  : is_data c (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) x -> is_data c (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) x
:= by
  intro h; simp_all [is_data, Option.map]
  generalize zdef : lookup x (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) = z at *
  cases z; simp_all; case _ e =>
  cases String.decEq x y
  case _ lem =>
    have lem := lookup_weaken_cls_mth wf lem zdef
    rw [lem]; simp_all
  case _ lem =>
    subst lem; simp_all [lookup, Entry.is_data]
    cases c <;> simp_all
    cases e <;> simp_all

theorem Ty.data?_global_weaken_ctors {G : GlobalEnv} (wf : ⊢ (Global.data ⟨y, K, n, ctors⟩ :: G))
  : Ty.data? c (Global.data ⟨y, K, 0, #()⟩ :: G) A -> Ty.data? c (Global.data ⟨y, K, n, ctors⟩ :: G) A
:= by
  intro h; simp_all [Ty.data?]
  generalize zdef : A.spine = z at *
  cases z <;> simp at *; case _ z =>
  rcases z with ⟨z, sp⟩; simp at *
  apply is_data_weaken_ctors wf h

theorem Ty.data?_global_weaken_cls_mth {G : GlobalEnv} (wf : ⊢ (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G))
  : Ty.data? c (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) A -> Ty.data? c (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) A
:= by
  intro h; simp_all [Ty.data?]
  generalize zdef : A.spine = z at *
  cases z <;> simp at *; case _ z =>
  rcases z with ⟨z, sp⟩; simp at *
  apply is_data_weaken_cls_mths wf h


theorem is_data_weaken {G : GlobalEnv} (wf : ⊢ (g::G)) : is_data c G x -> is_data c (g::G) x := by
  intro h; simp_all [is_data, Option.map]
  generalize zdef : lookup x G = z at *
  cases z; simp_all; case _ e =>
  have lem := lookup_weaken wf zdef
  rw [lem]; simp_all


theorem Ty.data?_global_weaken {G : GlobalEnv} (wf : ⊢ (g::G))
  : Ty.data? c G A -> Ty.data? c (g::G) A
:= by
  intro h; simp_all [Ty.data?]
  generalize zdef : A.spine = z at *
  cases z <;> simp at *; case _ z =>
  rcases z with ⟨z, sp⟩; simp at *
  apply is_data_weaken wf h

theorem lookup_kind_weaken_ctors (wf : ⊢ (Global.data ⟨y, D, n, ctors⟩ :: G))
  : lookup_kind (Global.data ⟨y, D, 0, #()⟩ :: G) x = some K ->
    lookup_kind (Global.data ⟨y, D, n, ctors⟩ :: G) x = some K
:= by
  intro h1; simp_all [lookup_kind, Option.map]
  generalize zdef : lookup x (Global.data ⟨y, D, 0, #()⟩ :: G) = z at *
  generalize wdef : lookup x (Global.data ⟨y, D, n, ctors⟩ :: G) = w at *
  cases z; simp at h1; case _ z =>
  cases w
  case _ =>
    simp_all; cases String.decEq x y
    case _ lem =>
      replace zdef := lookup_weaken_ctors wf lem zdef
      rw [wdef] at zdef; cases zdef
    case _ lem =>
      subst lem; simp [lookup] at zdef wdef
  case _ w =>
    simp_all; cases String.decEq x y
    case _ lem =>
      have lem := lookup_weaken_ctors wf lem zdef
      rw [wdef] at lem; cases lem; exact h1
    case _ lem =>
      subst lem; simp [lookup] at zdef wdef
      subst zdef wdef; simp_all [Entry.kind]


theorem lookup_kind_weaken_cls_mths (wf : ⊢ (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G))
  : lookup_kind (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) x = some K ->
    lookup_kind (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) x = some K
:= by
  intro h1; simp_all [lookup_kind, Option.map]
  generalize zdef : lookup x (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) = z at *
  generalize wdef : lookup x (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) = w at *
  cases z; simp at h1; case _ z =>
  cases w
  case _ =>
    simp_all; cases String.decEq x y
    case _ lem =>
      replace zdef := lookup_weaken_cls_mth wf lem zdef
      rw [wdef] at zdef; cases zdef
    case _ lem =>
      subst lem; simp [lookup] at zdef wdef
  case _ w =>
    simp_all; cases String.decEq x y
    case _ lem =>
      have lem := lookup_weaken_cls_mth wf lem zdef
      rw [wdef] at lem; cases lem; exact h1
    case _ lem =>
      subst lem; simp [lookup] at zdef wdef
      subst zdef wdef; simp_all [Entry.kind]

theorem Kinding.weaken_global_ctors {G : GlobalEnv} (wf : ⊢ (Global.data ⟨y, D, n, ctors⟩ :: G))
  : (Global.data ⟨y, D, 0, #()⟩ :: G)&Δ ⊢ A : K -> (Global.data ⟨y, D, n, ctors⟩ :: G)&Δ ⊢ A : K
| var h => var h
| global h => global $ Intermediate.lookup_kind_weaken_ctors wf h
| arrow j1 j2 => arrow (j1.weaken_global_ctors wf) (j2.weaken_global_ctors wf)
| all j1 => all (j1.weaken_global_ctors wf)
| app j1 j2 => app (j1.weaken_global_ctors wf) (j2.weaken_global_ctors wf)
| eq j1 j2 => eq (j1.weaken_global_ctors wf) (j2.weaken_global_ctors wf)


theorem Kinding.weaken_cls_mths {G : GlobalEnv} (wf : ⊢ (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G))
  : (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G)&Δ ⊢ A : K -> (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G)&Δ ⊢ A : K
| var h => var h
| global h => global $ Intermediate.lookup_kind_weaken_cls_mths wf h
| arrow j1 j2 => arrow (j1.weaken_cls_mths wf) (j2.weaken_cls_mths wf)
| all j1 => all (j1.weaken_cls_mths wf)
| app j1 j2 => app (j1.weaken_cls_mths wf) (j2.weaken_cls_mths wf)
| eq j1 j2 => eq (j1.weaken_cls_mths wf) (j2.weaken_cls_mths wf)


theorem SpineKinding.weaken_cls_mths {tst : GlobalEnv -> Core.Ty -> Bool}
  (wf : ⊢ (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G))
  (h : ∀ A : Core.Ty, tst (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) A -> tst (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) A)
  : Intermediate.SpineKinding v x (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G) (tst (Global.classDecl ⟨y, n, Ks, [], [], []⟩ :: G)) T ->
    Intermediate.SpineKinding v x (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ :: G) (tst (Global.classDecl ⟨y, n, Ks, fds, scs, mths⟩ ::G)) T
| .valid e j1 j2 j3 j4 =>
  let j1' := λ i => (j1 i).weaken_cls_mths wf
  let j2' := j2.weaken_cls_mths wf
  let j3' := h _ j3
  let j4' := λ e i => Ty.data?_global_weaken_cls_mth wf (j4 e i)
  .valid e j1' j2' j3' j4'


theorem SpineKinding.weaken_global {G : GlobalEnv} {tst : GlobalEnv -> Core.Ty -> Bool} (wf : ⊢ (g::G))
  (h : ∀ A, tst G A -> tst (g::G) A)
  : {T : Core.SpineTy} -> SpineKinding v x G (tst G) T -> SpineKinding v x (g::G) (tst (g::G)) T
| ⟨m1, Ks1, m2, Ks2, n, Ts, R⟩, valid e j1 j2 j3 j4 =>
  have lem2 : v = .openm → ∀ (i : Fin n), Ty.data? .opn (g::G) Ts[i] :=
    λ e i => Ty.data?_global_weaken wf (j4 e i)
  valid e (λ i => (j1 i).weaken_global wf) (j2.weaken_global wf) (h _ j3) lem2

theorem SpineKinding.weaken_global_ctors (wf : ⊢ (Global.data ⟨y, K, n, ctors⟩ :: G))
  : Intermediate.SpineKinding v x (Global.data ⟨y, K, 0, #()⟩ :: G) tst T ->
    Intermediate.SpineKinding v x (Global.data ⟨y, K, n, ctors⟩ :: G) tst T
| .valid e j1 j2 j3 j4 =>
  let j1' := λ i => (j1 i).weaken_global_ctors wf
  let j2' := j2.weaken_global_ctors wf
  let j4' := λ e i => Ty.data?_global_weaken_ctors wf (j4 e i)
  .valid e j1' j2' j3 j4'

theorem EntryWf.weaken {G : GlobalEnv} (wf : ⊢ (g::G))
  : EntryWf G e -> EntryWf (g::G) e
| data j => data (lookup_weaken wf j)
| ctor z K ctors i j1 e1 j2 j3 =>
  let j1' := lookup_weaken wf j1
  let j2' := j2.weaken_global (tst := λ _ => (Core.Ty.is_data z)) wf (by simp)
  let j3' := lookup_weaken wf j3
  ctor z K ctors i j1' e1 j2' j3'
| odata j1 => odata (lookup_weaken wf j1)
| defn j1 j2 => defn (j1.weaken_global wf) (lookup_weaken wf j2)
| octor j1 j2 => octor (j1.weaken_global wf (λ _ => Ty.data?_global_weaken wf)) (lookup_weaken wf j2)
| openm x mtype i j1 j2 j3 j4 =>
  let j1' := lookup_weaken wf j1
  let j2' := λ e h => (j2 e h).weaken_global (tst := λ _ _ => true) wf (by simp)
  let j3' := λ e h => (j3 e h).weaken_global (tst := λ _ _ => true) wf (by simp)
  let j4' := λ e h => (j4 e h).weaken_global wf (λ _ => Ty.data?_global_weaken wf)
  openm x mtype i j1' j2' j3' j4'

theorem EntryWf.from_lookup { G : Intermediate.GlobalEnv} :
  ⊢ G ->
  lookup x G = some e ->
  EntryWf G e
:= by
  intro wf h
  fun_induction lookup <;> try simp at h
  all_goals try (
  case _ ih =>
    have wf' := wf; cases wf; case _ wf _ =>
    replace ih := ih wf h
    apply EntryWf.weaken wf' ih
  )
  · subst h;
    cases wf; case _ wftl wfhd =>
    cases wfhd; case _ q1 q2 q3 =>
    constructor;
    simp [lookup]
  · case _ y K _ ctors _ ctors' _ ih =>
    simp [Vec.foldr_or_val_some] at h
    cases h
    case _ lem =>
      rcases lem with ⟨i, lem⟩
      subst ctors'; simp at lem
      rcases lem with ⟨⟨e1, e2⟩, e3⟩; subst e1; simp at *
      generalize zdef : ctors[i] = z
      rcases z with ⟨z, A⟩;
      have wf' := wf
      cases wf; case _ wf =>
      cases wf; case _ h1 h2 h3 h4 =>
      replace h4 := h4 i z A zdef
      rw [zdef] at e2; simp at e2; subst e2
      rcases h4 with ⟨q1, q2, q3⟩
      apply EntryWf.ctor y K ctors
      simp [lookup]; exact zdef
      · apply SpineKinding.weaken_global_ctors wf' q1
      · have e : (z = y) = False := by grind;
        simp [lookup, e];
        simp [Vec.foldr_or_val_some]; apply Or.inl
        exists i; simp [zdef];
        intro j hj
        replace e3 := e3 j hj; simp [zdef] at e3; apply e3
    case _ h =>
      rcases h with ⟨h1, h2⟩;
      let wf' := wf; cases wf; case _ wf _ =>
      replace ih := ih wf h1
      apply EntryWf.weaken wf' ih
  · subst h
    cases wf; case _ e wftl wfhd =>
    have wfhd' := wfhd
    simp at e; subst e
    cases wfhd; case _ =>
    constructor;
    case _ j =>
      apply Kinding.weaken_global (by constructor; apply wfhd'; apply wftl) j
    simp [lookup]
  case _ e =>
    have wf' := wf
    simp at e; subst e; subst e;
    cases wf; case _ wf =>
    cases wf; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
    clear c1 c2 c3 c4 c5
    apply EntryWf.odata
    · simp[lookup]
  case _ cls_name na KcU fds sds mths G _ _ h1 i h2 _ _ mn τ h3 =>
    subst e; simp [List.findIdx?_eq_some_iff_getElem] at h2
    rcases h2 with ⟨hi, h2, h4⟩
    simp [List.getElem?_eq_getElem hi] at h3
    simp [h3] at h2; subst x;
    apply EntryWf.openm (n := na) (Ks1 := KcU) (mthTy := .funDep) (x := cls_name) (scsτs := sds) (mτs := mths) (fdτs := fds) (i := i)
    · simp [lookup]
    · simp; intro h; intro dms det; cases wf;
      case _ wf h =>
      cases h
      sorry
    · simp
    · simp
  case _ cls_name na KsU fds scs mths _ _ h1 i h2 mn τ h3 =>
    subst e; simp [List.findIdx?_eq_some_iff_getElem] at h2
    rcases h2 with ⟨hi, h2, h4⟩
    simp [List.getElem?_eq_getElem hi] at h3
    simp [h3] at h2; subst x;
    apply EntryWf.openm (n := na) (Ks1 := KsU) (mthTy := .supCls) (x := cls_name) (scsτs := scs) (mτs := mths) (fdτs := fds) (i := i)
    · simp [lookup];
    · simp
    · simp
    · simp [List.getElem?_eq_getElem hi];
      have wf' := wf
      cases wf; case _ wf =>
      cases wf; case _ c _ _ _ _ _ _ _ _ =>
      replace c := c i hi
      rcases c with ⟨mn, τ, ca, cb⟩;
      intro ca'; simp [ca] at ca'; rcases ca' with ⟨e1, e2⟩; subst e1 e2
      apply cb.weaken_cls_mths wf' (by intro T h; apply Ty.data?_global_weaken_cls_mth wf' h)


  case _ cls_name na KsU fds scs mths _ h1 i h2 mn τ h3 =>
    subst e; simp [List.findIdx?_eq_some_iff_getElem] at h2
    rcases h2 with ⟨hi, h2, h4⟩
    simp [List.getElem?_eq_getElem hi] at h3
    simp [h3] at h2; subst x;
    apply EntryWf.openm (n := na) (Ks1 := KsU) (mthTy := .clsMth) (x := cls_name) (scsτs := scs) (mτs := mths) (fdτs := fds) (i := i)
    · simp [lookup];
    · simp
    · simp [List.getElem?_eq_getElem hi];
      have wf' := wf
      cases wf; case _ wf =>
      cases wf; case _ c _ _ _ =>
      replace c := c i hi
      rcases c with ⟨mn, τ, ca, cb⟩;
      intro ca'; simp [ca] at ca'; rcases ca' with ⟨e1, e2⟩; subst e1 e2
      apply cb.weaken_cls_mths (tst := λ _ _ => true) wf' (by simp)
    · simp

  case _ e =>
    have wf' := wf
    cases wf; case _ wf =>
    cases wf; case _ h1 _ _ _ _ _ =>
    simp at e; subst e; subst e; constructor;
    apply h1.weaken_global wf'; intro T h2; apply Ty.data?_global_weaken wf' h2
    simp [lookup]

theorem lookup_none_ctor? {Γ : Intermediate.GlobalEnv} (wf : ⊢ Γ) :
  Intermediate.lookup s Γ = none ->
  Intermediate.lookup q Γ = some w ->
  Intermediate.Entry.ctor? s Core.DataConst.opn w = true  ->
  False
:= by
  intro h1 h2 h3
  simp [Intermediate.Entry.ctor?] at h3
  cases w <;> simp at h3
  case _ q spty =>
  rcases spty with ⟨na, Ks1, nb, Ks2, nc, As, R⟩
  simp at h3; split at h3 <;> simp at h3
  subst h3; case _ h3 =>
  have e := Intermediate.lookup_name_agrees h2; simp [Intermediate.Entry.name] at e; subst e
  have lem2 := EntryWf.from_lookup wf h2
  cases lem2; case _ lem1 lem2 =>
  cases lem1; case _ Δ c2 c3 c4 c5 c6 =>
  subst Δ;
  unfold Ty.data? at c6; simp [h3, is_data, h1] at c6;


theorem Query.opn_strengthen_ctor {Γ : Intermediate.GlobalEnv}
  (wf : ⊢ (Intermediate.Global.data ⟨s, K, ⟨n, ctors⟩⟩ :: Γ)) :
  Intermediate.Query ((Intermediate.Global.data ⟨s, K, ⟨n, ctors⟩⟩ :: Γ)) Core.DataConst.opn q Ts ->
  Intermediate.Query Γ Core.DataConst.opn q Ts
:= by
  intro h
  induction h
  case _ => apply VecTyping.nil
  case _ h1 h2 ih =>
    apply VecTyping.cons
    simp [Intermediate.lookup_ctor?] at h1;
    split at h1 <;> try simp at h1;
    case _ bsp =>
      simp [Intermediate.lookup_ctor?]; simp [bsp];
      simp[Option.getD_eq_iff] at h1; rcases h1 with ⟨ent, lk, h1⟩; simp [Intermediate.lookup] at lk;
      cases wf; case _ wftl wfhd =>
      cases wfhd
      split at lk
      case _ e => subst e; cases lk; case _ lk _ => exfalso; simp [Intermediate.Entry.ctor?] at h1
      replace lk := Vec.foldr_or lk;
      cases lk
      case _ lk =>
        exfalso
        rcases lk with ⟨i, lk⟩
        cases ent <;> simp at *
        simp [Intermediate.Entry.ctor?] at h1
      case _ e => simp [e]; apply h1
    apply ih


theorem Query.opn_strengthen_defn {Γ : Intermediate.GlobalEnv}
  (wf : ⊢ (Intermediate.Global.defn ⟨s, T, t⟩ :: Γ)) :
  Intermediate.Query ((Intermediate.Global.defn ⟨s, T, t⟩ :: Γ)) Core.DataConst.opn q Ts ->
  Intermediate.Query Γ Core.DataConst.opn q Ts
:= by
  intro h
  induction h
  case _ => apply VecTyping.nil
  case _ h1 h2 ih =>
    apply VecTyping.cons
    simp [Intermediate.lookup_ctor?] at h1;
    split at h1 <;> try simp at h1;
    case _ bsp =>
      simp [Intermediate.lookup_ctor?]; simp [bsp];
      simp[Option.getD_eq_iff] at h1; rcases h1 with ⟨ent, lk, h1⟩; simp [Intermediate.lookup] at lk;
      cases wf; case _ wftl wfhd =>
      cases wfhd
      split at lk
      case _ e => subst e; cases lk; case _ lk _ => exfalso; simp [Intermediate.Entry.ctor?] at h1
      simp [lk]; apply h1
    apply ih



theorem Query.opn_strengthen_class {Γ : Intermediate.GlobalEnv}
  (wf : ⊢ (Intermediate.Global.classDecl ⟨s, n, K, fds, scs, mths⟩ :: Γ)) :
  Intermediate.Query ((Intermediate.Global.classDecl ⟨s, n, K, fds, scs, mths⟩ :: Γ)) Core.DataConst.opn q Ts ->
  Intermediate.Query Γ Core.DataConst.opn q Ts
:= by
  intro h
  induction h
  case _ => apply VecTyping.nil
  case _ h1 h2 ih =>
    apply VecTyping.cons
    simp [Intermediate.lookup_ctor?] at h1;
    split at h1 <;> try simp at h1;
    case _ bsp =>
      simp [Intermediate.lookup_ctor?]; simp [bsp];
      simp[Option.getD_eq_iff] at h1; rcases h1 with ⟨ent, lk, h1⟩; simp [Intermediate.lookup] at lk;
      cases wf; case _ wftl wfhd =>
      cases wfhd
      split at lk
      case _ e => subst e; cases lk; case _ lk _ => exfalso; simp [Intermediate.Entry.ctor?] at h1
      split at lk <;> try simp at lk
      split at lk <;> try simp at lk
      split at lk <;> try simp at lk
      simp [lk]; apply h1
      split at lk <;> try simp at lk
      simp [lk]; apply h1
      subst lk; simp [Intermediate.Entry.ctor?] at h1
      split at lk <;> try simp at lk
      simp [Intermediate.Entry.ctor?] at h1
      simp [lk]; apply h1
      subst lk;
      case _ i h _ _ _ _ =>
        sorry
      case _ i h =>
        simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨hi, h1, h2⟩
        simp [List.getElem?_eq_getElem hi] at lk; subst ent
        sorry
    apply ih



theorem Query.strength_inst1 {Γ : Intermediate.GlobalEnv} :
  Intermediate.Query (.cons (.instDecl ⟨iname, cls1, na, nb, nc, KsU, KsE , Tys , fds , scs, mths⟩) Γ) v #(q) #(T) ->
  T.spine = some (cls2, tys) ->
  q ≠ iname ->
  Intermediate.Query Γ v #(q) #(T)
:= by
  intro h1 h2 h3
  cases h1; case _ h1 h4 =>
  simp [Intermediate.lookup_ctor?, h2, Intermediate.lookup_ctor?, Intermediate.lookup, Option.getD_eq_iff] at h1;
  rcases h1 with ⟨_, h1a, h1b⟩
  constructor
  have lem : (q = iname) = False := by grind;
  generalize ite_def : (if q = iname then
              some
                (Intermediate.Entry.octor iname
                  ⟨na, (KsU, ⟨nb, (KsE, ⟨nc, (Tys, (gt#cls1).mkApps_nats (List.range na).reverse)⟩)⟩)⟩)
            else Intermediate.lookup q Γ) = ite at *
  conv at ite_def =>
    lhs
    simp [ite_cond_eq_false (h := by apply lem)]
  simp [Intermediate.lookup_ctor?, h2, Option.getD_eq_iff];
  cases ite;
  split at h1a
  contradiction
  simp [ite_def] at h1a
  case _ val =>
      exists val; apply And.intro; apply ite_def;
      split at h1a;
      simp at h1a; case _ w e1 =>
        subst e1; subst w;
        contradiction
      simp [ite_def] at h1a; subst h1a; apply h1b
  constructor


theorem Query.strengthen_inst {Γ : Intermediate.GlobalEnv} {qs : Vec String pn} {Ts : Vec Core.Ty pn} :
  Intermediate.Query (.cons (.instDecl ⟨iname, cls1, na, nb, nc, KsU, KsE , Tys , fds , scs, mths⟩) Γ) v qs Ts ->
  (∀ i : Fin pn, ∃ tys, Ts[i].spine = some (cls2, tys)) ->
  (∀ i : Fin pn, qs[i] ≠ iname) ->
  Intermediate.Query Γ v qs Ts
:= by
  intro h1 h2 h3
  induction h1
  case _ => apply VecTyping.nil
  case _  q T k qs Ts hd tl ih =>

    have h2' := h2 0; simp at h2'; rcases h2' with ⟨tys', h2'⟩
    have h3' := h3 0; simp at h3'
    have e : (q = iname) = False := by grind
    simp [Intermediate.lookup_ctor?, h2', Intermediate.lookup_ctor?, Intermediate.lookup, Option.getD_eq_iff, e] at hd;
    replace h3 : ∀ (i : Fin k), qs[i] ≠ iname := by intro i; apply h3 i.succ;
    replace h2 : ∀ (i : Fin k), ∃ tys2, Ts[i].spine = some (cls2, tys2) := by intro i; apply h2 i.succ;

    apply VecTyping.cons
    · rcases hd with ⟨e, hd1, hd2⟩; simp [lookup_ctor?, h2', hd1, hd2]
    · apply ih h2 h3


theorem Query.strengthen_om_inst {Γ : Intermediate.GlobalEnv} {qs : Vec String pn} {Ts : Vec Core.Ty pn} :
  Intermediate.Query (.cons (.instDecl ⟨iname, cls1, na, nb, nc, KsU, KsE , Tys , fds , scs, mths⟩) Γ) v qs Ts ->
  Intermediate.Query (.cons (.instDecl ⟨iname, cls1, na, nb, nc, KsU, KsE , Tys , [] , [], []⟩) Γ) v qs Ts
:= by
  intro h1
  induction h1
  case _ => apply VecTyping.nil
  case _  q T k qs Ts hd tl ih =>
    apply VecTyping.cons
    · sorry
    · apply ih



theorem lookup_openm_shape {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls .clsMth ⟨na, Ks1, nb, Ks2, nc, As, R⟩) ->
  nc = 1 ∧ (∃ (T: Core.Ty) (tys : List Core.Ty), As ≍ #(T) ∧ T.spine = some (cls, tys) ∧ tys = (List.range na).reverse.map (t#·))
:= by
  intro h
  induction wf
  case _ => simp [Intermediate.lookup] at h
  case _ wfhd wftl ih =>
    cases wfhd
    case data =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ =>
        replace h := Vec.foldr_or h
        cases h
        case _ h => rcases h with ⟨i, h⟩; simp at h
        case _ h => apply ih h.2
    case defn =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ => apply ih h
    case classDecl _  s _ Ks1 scs mτs c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      split at h
      case _ h1 =>
        simp at h1;
        split at h
        case _ => sorry -- apply ih h
        case _ h2 =>
        split at h
        apply ih h
        cases h;
      case _  h1 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h1
        split at h;
        · simp at h; rcases h with ⟨e1, e2, e3⟩; subst e1 e2 e3;
          case _ i _ mn _ h2 =>
          replace c8 := c8 i (by grind);
          rcases c8 with ⟨mn, R, T, tys, T_shape, tys_eq, scsi, Rj⟩
          simp [List.getElem?_eq_some_iff] at h2; rcases h2 with ⟨hi, h2⟩
          simp [h2] at scsi; rcases scsi with ⟨e1, e2, e3⟩; subst e1 e2;
          simp at e3; rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3;
          rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3; rcases e3 with ⟨e1, e2⟩
          subst e1; subst e2; simp; simp [tys_eq] at T_shape;
          apply T_shape
        · apply ih h
    case inst =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ => apply ih h



theorem lookup_supcls_openm_shape {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls .supCls ⟨na, Ks1, nb, Ks2, nc, As, R⟩) ->
  nb = 0 ∧ nc = 1 ∧ (∃ (T: Core.Ty) (tys : List Core.Ty), As ≍ #(T) ∧ T.spine = some (cls, tys) ∧ tys = (List.range na).reverse.map (t#·))
:= by
  intro h
  induction wf
  case _ => simp [Intermediate.lookup] at h
  case _ wfhd wftl ih =>
    cases wfhd
    case data =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      replace h := Vec.foldr_or h
      cases h
      case _ h => rcases h with ⟨i, h⟩; simp at h
      case _ h => rcases h with ⟨_, h⟩; apply ih h
    case defn =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ => apply ih h
    case classDecl _ s na Ks1 scs mτs c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      split at h
      case _ h1 =>
        simp at h1;
        split at h
        case _ => sorry -- apply ih h
        case _ i h2 =>
        split at h
        case _ =>
          apply ih h
        case _ h3 =>
          simp at h
          rcases h with ⟨e1, e2, e3⟩; subst e1 e2 e3
          simp [List.getElem?_eq_some_iff] at h3; rcases h3 with ⟨hi, h3⟩
          replace c10 := c10 i (by grind);
          rcases c10 with ⟨mn', R, T, tys, SC, tys2, T_shape, tys_eq, R_shape, c10a, c10b, c10c⟩
          rw[h3] at c10a; simp at c10a; rcases c10a with ⟨e1, e2, e3⟩; subst e1 e2
          rcases e3 with ⟨e1, e2, e3⟩; simp; simp [T_shape, tys_eq]
      case _  i h1 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h1
        replace c8 := c8 i (by grind)
        rcases c8 with ⟨mn, R, T, tys, T_spine, tys_eq, c8a, c8b⟩
        split at h;
        · simp at h
        · apply ih h
    case inst =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ => apply ih h


theorem lookup_openm_no_cls {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls mthty spTy) ->
  ¬ Intermediate.lookup cls G = none
:= by
  intro h1 h2
  induction wf
  simp [Intermediate.lookup] at h1
  case _ g gs wf ih =>
  cases g
  case data =>
    cases gs; case _ c1 c2 c3 =>
    simp [Intermediate.lookup] at h1 h2
    split at h1 <;> simp at *
    replace h1 := Vec.foldr_or h1;
    cases h1
    case _ h2 => simp at h2
    case _ h1 =>
      split at h2 <;> try simp at *
      simp [Vec.foldr_or_val_eq_none] at h2
      rcases h2 with ⟨h2, _⟩
      apply ih h1.2 h2
  case classDecl =>
    cases gs; case _ c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
    clear c1 c2 c3 c4 c5 c6 c7 c8 c9
    simp [Intermediate.lookup] at h1 h2
    split at h1 <;> simp at *
    split at h2 <;> try simp at *
    split at h1
    case _ e =>
      split at h2 <;> try simp at h2
      split at h2 <;> try simp at h2
      split at h1 <;> try simp at h1
      split at h1 <;> try simp at h1
      split at h2 <;> try simp at h2
      case _ e1 e2 => apply ih h1 h2
      split at h2 <;> try simp at h2
      apply ih h1 h2
      split at h1 <;> try simp at h1
      case _ i q1 _ q2 =>
        simp [List.findIdx?_eq_some_iff_getElem] at q1
        rcases q1 with ⟨e1, e2, e3⟩;
        subst e2; simp_all;
      case _ =>
         rcases h1 with ⟨e1, e2, e3, e4⟩; subst e1 e2 e3 e4;
         contradiction
      case _ =>
        sorry
      case _ =>
        sorry
      case _ =>
        sorry
      -- subst e1 e2; contradiction;
      -- split at h1 <;> try simp at h1
      -- split at h2 <;> try simp at h2
      -- apply ih h1 h2
      -- split at h2 <;> try simp at h2
      -- split at h1 <;> try simp at h1
      -- apply ih h1 h2
      -- rcases h1 with ⟨e1, e2, e3, e4⟩; subst e1 e2 e3 e4; contradiction
      -- case _ h =>
      --   simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨hi, h, _⟩
      --   simp [List.getElem?_eq_getElem hi] at h2
    case _ h =>
    simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨hi, h, _⟩
    simp [List.getElem?_eq_getElem hi] at h1; rcases h1 with ⟨e1, e2, e3⟩; subst e2; contradiction
  case defn =>
    cases gs; case _ c =>
    simp [Intermediate.lookup] at h1 h2
    split at h1 <;> simp at *
    split at h2 <;> try simp at *
    apply ih h1 h2
  case instDecl =>
    cases gs
    simp [Intermediate.lookup] at h1 h2
    split at h1 <;> simp at *
    split at h2 <;> try simp at *
    apply ih h1 h2

theorem lookup_openm_index_cls_mth {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls .clsMth spTy) ->
  Intermediate.lookup cls G = some (Intermediate.Entry.odata cls K fds scs mτs) ->
  (∃ j, ∃ (h : j < mτs.length), mτs[j].1 = mn)
:= by
 intro h1 h2
 induction wf
 case _ => simp [Intermediate.lookup] at h1
 case _ wfhd wftl ih =>
 cases wfhd <;> simp [Intermediate.lookup] at h1 h2
 case data =>
   split at h1 <;> simp at *
   split at h2 <;> try simp at *;
   replace h1 := Vec.foldr_or h1;
   cases h1
   case _ h1 =>
     replace h2 := Vec.foldr_or h2
     cases h2
     case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
     case _ h2 => rcases h1 with ⟨_, h1⟩; simp at h1
   case _ h1 =>
     replace h2 := Vec.foldr_or h2
     cases h2
     case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
     case _ h2 =>
       rcases h1 with ⟨h1a, h1b⟩; rcases h2 with ⟨h2a, h2b⟩
       apply ih h1b h2b
 case defn =>
   split at h1 <;> try simp at *
   split at h2 <;> try simp at *;
   apply ih h1 h2
 case classDecl scsτs mτs c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 =>
   clear c1 c2 c3 /-c4-/ c5 c6 c7 c8 c9 c10
   split at h1 <;> try simp at h1

   split at h2 <;> try simp at h2
   split at h1 <;> try simp at h1
   case _ e h3 =>
     subst e; simp at h2; rcases h2 with ⟨e1, e2, e3⟩; subst e1; simp at e2; subst K;
     rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2 e3
     split at h1 <;> try simp at h1
     split at h1 <;> try simp at h1
     case _ h2 =>
       sorry -- simp [c4] at lem
     case _ i h2 =>
       simp [List.findIdx?_eq_some_iff_getElem] at h2;
       rcases h2 with ⟨hi, h2, h4⟩;
       simp [List.getElem?_eq_getElem hi] at h1
     case _ => sorry
   case _  e i h3 =>
     subst e; simp at h2; rcases h2 with ⟨e1, e2, e3⟩; subst e1; simp at e2; subst K;
     rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2 e3;
     simp[List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨h, h3, _⟩; symm at h3
     exists i; exists h
   case _ =>
     split at h1
     case _ =>
       split at h2
       split at h1 <;> try simp at h1
       · split at h2 <;> try simp at h2
         · sorry -- apply ih h1 h2
         · split at h2 <;> try simp at h2;
           sorry -- apply ih h1 h2
       case _ i h2 =>
         simp [List.findIdx?_eq_some_iff_getElem] at h2;
         rcases h2 with ⟨hi, h2, h3⟩
         simp [List.getElem?_eq_getElem hi] at h1
       case _ h3 =>
         simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, _⟩
         simp [List.getElem?_eq_getElem hi] at h2
     case _ h3 =>
       simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, _⟩
       simp [List.getElem?_eq_getElem hi] at h1; rcases h1 with ⟨h1, h2, h3⟩; subst h2; contradiction
 case inst =>
   split at h1 <;> simp at *
   split at h2 <;> try simp at *
   apply ih h1 h2


theorem lookup_openm_index_supCls {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls .supCls spTy) ->
  Intermediate.lookup cls G = some (Intermediate.Entry.odata cls K fds scs mτs) ->
  (∃ j, ∃ (h : j < scs.length), scs[j].1 = mn)
:= by
 intro h1 h2
 induction wf
 case _ => simp [Intermediate.lookup] at h1
 case _ wfhd wftl ih =>
 cases wfhd <;> simp [Intermediate.lookup] at h1 h2
 case data =>
   split at h1 <;> simp at *
   split at h2 <;> try simp at *;
   replace h1 := Vec.foldr_or h1;
   cases h1
   case _ h1 =>
     replace h2 := Vec.foldr_or h2
     cases h2
     case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
     case _ h2 => rcases h1 with ⟨_, h1⟩; simp at h1
   case _ h1 =>
     replace h2 := Vec.foldr_or h2
     cases h2
     case _ h2 => rcases h2 with ⟨i, h2⟩; simp at h2
     case _ h2 =>
       rcases h1 with ⟨h1a, h1b⟩; rcases h2 with ⟨h2a, h2b⟩
       apply ih h1b h2b
 case defn =>
   split at h1 <;> try simp at *
   split at h2 <;> try simp at *;
   apply ih h1 h2
 case classDecl c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 =>
   clear c1 c2 c3 /-c4-/ c5 c6 c9 c10
   split at h1 <;> try simp at h1
   split at h2 <;> try simp at h2
   split at h1 <;> try simp at h1
   case _ h4 _ _ _ e h3 =>
     subst e; simp at h2; rcases h2 with ⟨e1, e2, e3⟩; subst e1; simp at e2; subst K;
     rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2 e3
     split at h1 <;> try simp at h1
     split at h1 <;> try simp at h1
     case _ h2 =>
       have lem := Intermediate.lookup_openm_no_cls wftl h1
       apply ih h1
       sorry -- simp [c4] at lem
     case _ i h2 =>
       simp [List.findIdx?_eq_some_iff_getElem] at h2; rcases h2 with ⟨hi, h2, h3⟩
       simp [List.getElem?_eq_getElem hi] at h1
     case _ i h2 =>
       simp [List.findIdx?_eq_some_iff_getElem] at h2; rcases h2 with ⟨hi, h2, h3⟩
       simp [List.getElem?_eq_getElem hi] at h1
       exists i; exists hi; symm; apply h2
   case _  e i h3 =>
     subst e; simp at h2; rcases h2 with ⟨e1, e2, e3⟩; subst e1; simp at e2; subst K;
     rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2 e3
     simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h2, h3⟩
     simp [List.getElem?_eq_getElem hi] at h1
   case _ =>
     split at h1
     case _ =>
       split at h2
       split at h1 <;> try simp at h1
       · split at h2 <;> try simp at h1
         case _ =>
           split at h2 <;> try simp at h2
           case _ h =>
             split at h1 <;> try simp at h1
             apply ih h1 h2
             case _ i h3 =>
               simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h4⟩
               simp [List.getElem?_eq_getElem hi] at h1
           case _ i h3 =>
             simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h4⟩
             simp [List.getElem?_eq_getElem hi] at h2
         case _ i h3 =>
         simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h4⟩
         simp [List.getElem?_eq_getElem hi] at h2
       case _ i h3 =>
         simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, h4⟩
         simp [List.getElem?_eq_getElem hi] at h1 h2
         rcases h1 with ⟨e1, e2, e3⟩; subst e2;
         exists i;
       case _ h3 =>
         simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, _⟩
         simp [List.getElem?_eq_getElem hi] at h2
     case _ h3 =>
       simp [List.findIdx?_eq_some_iff_getElem] at h3; rcases h3 with ⟨hi, h3, _⟩
       simp [List.getElem?_eq_getElem hi] at h1 h2
 case inst =>
   split at h1 <;> simp at *
   split at h2 <;> try simp at *
   apply ih h1 h2

theorem lookup_ctor?_strengthen_inst :
  Intermediate.lookup_ctor?
      (Intermediate.Global.instDecl ⟨qs1, cls_name, na, nb, nc, KsU, KsE, As, fds, scs, mths⟩ :: Γ)
      Core.DataConst.opn qs2 T1 ->
  qs1 ≠ qs2 ->
  Intermediate.lookup_ctor? Γ Core.DataConst.opn qs2 T1
:= by
  intro h e
  simp [Intermediate.lookup_ctor?] at h
  split at h <;> try simp at h
  case _ d tys tsp =>
  replace e : (qs2 = qs1) = False := by grind
  simp [lookup, e] at h
  simp [Intermediate.lookup_ctor?, tsp]
  apply h

theorem Kinding.spine_lemma {s : String} {K : Core.Kind} {T : Core.Ty}:
  T.spine = some (s,  tys) ->
  ((Kinding G Δ T K) <-> (∃ (κ : Core.Kind) (kc : Nat) (κs : Vec Core.Kind kc) (hi : tys.length = κs.length) (hk : Core.Kind.mk_kind K κs = κ), (G&Δ ⊢ gt#s : κ) ∧ ∀ (i : Fin kc), G&Δ ⊢ tys[i]'(by grind) : κs[i]))
:= by
  intro h
  fun_induction Core.Ty.spine generalizing s tys K <;> simp at h
  case _ =>
    rcases h with ⟨e1, e2⟩; subst e1 e2; simp;
    apply Iff.intro
    · intro h; exists K; apply And.intro; apply h; exists 0; exists #(); simp [Core.Kind.mk_kind]
    · intro h; rcases h with ⟨κ, h1, _, Ks, h2, h3, _⟩; subst h3; cases Ks; simp [Core.Kind.mk_kind] at h2; subst h2; apply h1
  case _ f a ih =>
    simp [Option.bind_eq_some_iff] at h; rcases h with ⟨s, tys, h1, h2, h3⟩
    subst h2
    subst h3
    apply Iff.intro
    · intro h; cases h;
      case _ Ka ja jf =>
      replace ih := @ih tys s (Ka -:> K) h1; simp [ih] at jf
      rcases jf with ⟨cls_k, js, n, κ, h1, w, h2⟩
      generalize ksdef : (#(Ka) ++ κ.reverse).reverse = ks at *
      subst n; exists cls_k; exists tys.length + 1; exists ks
      constructor
      constructor
      apply And.intro
      apply js; intro i
      · simp only [<-ksdef];
        cases i using Fin.reverseInduction
        case _ => simp; apply ja
        case _ i h =>
        simp [Vec.reverse_reverse];
        replace h2 := h2 i;
        have lem : κ[i] = (κ.concat Ka)[i.castSucc] := by grind
        simp only [<-lem]; apply h2
      simp [<-h1, Core.Kind.mk_kind,<-ksdef];
      simp

    · intro h;
      replace h' := h
      rcases h with ⟨cls_k, kc, κs, hi, hk, j1, j2⟩
      simp at hi; subst kc;
      have j2' := j2 (Fin.last tys.length); simp at j2';
      generalize aKdef : κs[Fin.last tys.length] = aK at *
      replace ih := @ih tys s (aK -:> K) h1
      apply Kinding.app (A := aK)
      simp [ih]; exists cls_k; apply And.intro
      · apply j1
      · exists tys.length;
        exists κs.init -- everything by the last guy
        apply And.intro
        · simp [<-hk, Core.Kind.mk_kind];
          conv =>
            rhs
            rw [<-Vec.init_concat (vs := κs), Vec.concat_reverse]
          simp;
          subst aK; simp [Vec.last_is_last]
        · exists rfl
          intro i; replace j2 := j2 i.castSucc; simp at j2;
          have lem : κs[i.castSucc] = κs.init[i] := by apply indexing_is_weird
          simp only [<-lem]; apply j2


      apply j2'

theorem lookup_fundep_openm_shape {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls .funDep ⟨na, Ks1, nb, Ks2, nc, As, R⟩) ->
  nb = 0 ∧ nc = 2 ∧ (∃ (T1 T2: Core.Ty) (tys1 tys2 : List Core.Ty), As ≍ #(T1, T2) ∧ T1.spine = some (cls, tys1) ∧ T2.spine = some (cls, tys2))
:= by
  intro h
  induction wf
  case _ => simp [Intermediate.lookup] at h
  case _ wfhd wftl ih =>
    cases wfhd
    case data =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ =>
        replace h := Vec.foldr_or h
        cases h
        case _ h => rcases h with ⟨i, h⟩; simp at h
        case _ h => apply ih h.2
    case defn =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ => apply ih h
    case classDecl _  s _ Ks1 scs mτs c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      split at h
      case _ h1 =>
        simp at h1;
        split at h
        case _ =>

          sorry -- apply ih h
        case _ h2 =>
        split at h
        apply ih h
        cases h;
      case _  h1 =>
        simp [List.findIdx?_eq_some_iff_getElem] at h1
        split at h;
        · simp at h; -- rcases h with ⟨e1, e2, e3⟩; subst e1 e2 e3;
          -- case _ i _ mn _ h2 =>
          -- replace c8 := c8 i (by grind);
          -- rcases c8 with ⟨mn, R, T, tys, T_shape, tys_eq, scsi, Rj⟩
          -- simp [List.getElem?_eq_some_iff] at h2; rcases h2 with ⟨hi, h2⟩
          -- simp [h2] at scsi; rcases scsi with ⟨e1, e2, e3⟩; subst e1 e2;
          -- simp at e3; rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3;
          -- rcases e3 with ⟨e1, e2, e3⟩; subst e1 e2; simp at e3; rcases e3 with ⟨e1, e2⟩
          -- subst e1; subst e2; simp; simp [tys_eq] at T_shape;
          -- apply T_shape
        · apply ih h
    case inst =>
      simp [Intermediate.lookup] at h; split at h
      case _ e => subst e; simp at h
      case _ => apply ih h


theorem lookup_openm_index_funDep {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup mn G = some (Intermediate.Entry.openm mn cls .funDep spTy) ->
  Intermediate.lookup cls G = some (Intermediate.Entry.odata cls K fds scs mτs) ->
  (∃ j, ∃ (h : j < fds.length), fds[j].1 = mn ∧ spTy = fds[j].2.2.2)
:= by sorry

theorem lookup_openm_funDeps_in_cls {G : Intermediate.GlobalEnv} (wf : ⊢ G):
  Intermediate.lookup cls G = some (Intermediate.Entry.odata cls K fd_τs sc_τs m_τs) ->
  ∀ (j : Nat) (hj : j < fd_τs.length),
    Intermediate.lookup fd_τs[j].fst Γ' =
      some (Intermediate.Entry.openm fd_τs[j].fst cls_name Intermediate.OpenMethodType.funDep fd_τs[j].snd.snd.snd) := by
  intro h1
  fun_induction lookup <;> try simp at h1
  sorry
  sorry
  sorry
  sorry
  sorry
  sorry
  sorry
  sorry


theorem get_all_odata_exhaustive {Γ : GlobalEnv} :
   Intermediate.lookup_ctor? Γ Core.DataConst.opn q T ->
   T.spine = some (cls, tys) ->
   ∃ (i n1 n2 : Nat), (get_all_odata cls Γ)[i]? = some (q, n1, n2)
:= by
  intro h1 h2
  fun_induction get_all_odata <;> simp [lookup_ctor?, h2, Intermediate.lookup] at *
  case _ iname _ _ _ _ _ _ _ _ _ _ _ ns h3 ih =>
    subst h3
    cases decEq q iname
    case _ ne =>
      replace ne : (q = iname) = False := by grind
      simp [ne] at h1;
      replace ih := ih h1; rcases ih with ⟨i, n1, n2, ih⟩;
      simp [ns]; exists i + 1; exists n1; exists n2
    case _ e => subst e; simp at h1; exists 0; simp
  case _ iname _ _ _ _ _ _ _ _ _ _ _ ns h3 ih =>
    cases decEq q iname
    case _ =>
      replace ne : (q = iname) = False := by grind
      simp [ne] at h1
      replace ih := ih h1; rcases ih with ⟨i, n1, n2, ih⟩;
      simp [ns]; exists i; exists n1; exists n2
    case _ e =>
      subst e
      simp [Entry.ctor?, Core.Ty.mkApps_nats_spine] at h1;
      contradiction
  case _ hd tl _ ih =>
    generalize zdef : lookup q (hd :: tl) = z at *
    cases hd <;> simp [lookup] at zdef
    case _ a _ =>
      cases decEq q a.name
      case _ =>
        have ne : (q = a.name) = False := by grind
        simp [ne] at zdef;
        cases z <;> simp at h1
        simp [Vec.foldr_or_val_some] at zdef;
        cases zdef;
        case _ h => rcases h with ⟨i, ⟨h1, h2⟩, h3⟩; subst h1 h2; simp [Entry.ctor?] at h1
        case _ h =>
        rcases h with ⟨h2, h3⟩;
        simp [h2] at ih; replace ih := ih h1; apply ih
      case _ =>
        subst q; simp at zdef; subst z; simp [Entry.ctor?]at h1
    case _ a _ => -- defn
      cases decEq q a.name
      case _ =>
        have ne : (q = a.name) = False := by grind
        simp [ne] at zdef;
        subst z; apply ih h1
      case _ =>
        subst q; simp at zdef; subst z; simp [Entry.ctor?]at h1
    case _ a _ => -- cls
      cases decEq q a.name
      case _ =>
        have ne : (q = a.name) = False := by grind
        simp [ne] at zdef;
        split at zdef <;> try simp at zdef
        case _ =>
          split at zdef <;> try simp at zdef
          case _ =>
            split at zdef <;> try simp at zdef
            subst z; apply ih h1
            case _ i h =>
              simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨hi, h, h3⟩; subst h;
              split at zdef <;> try simp at *
              subst z; apply ih h1
              subst z; simp [Entry.ctor?] at h1
          case _ i h =>
            simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨hi, h, h3⟩; subst h;
            split at zdef <;> try simp at *
            subst z; apply ih h1
            subst z; simp [Entry.ctor?] at h1
        case _ i h =>
          simp [List.findIdx?_eq_some_iff_getElem] at h; rcases h with ⟨hi, h, h3⟩; subst h;
          split at zdef <;> try simp at *
          subst z; simp [Entry.ctor?] at h1
          subst z; apply ih h1
      case _ =>
        subst q; simp at zdef; subst z; simp [Entry.ctor?] at h1
    case _ c => exfalso; apply c; rfl


end Intermediate
