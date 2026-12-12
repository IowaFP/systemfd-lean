import Common.Vec
import Core.Term
import Core.Reduction
import Core.Typing
import Core.Global

open Lilac

namespace Core

theorem lookup_name_agrees : lookup x G = some e -> e.name = x := by
  intro h; fun_induction lookup <;> simp_all
  all_goals try solve | subst h; simp [Entry.name]
  case _ n y K ctors tl ctors' h2 ih =>
  generalize zdef : lookup x tl = z at *
  replace h := Vec.foldr_or h
  cases h
  case _ h => rcases h with ⟨i, h⟩; simp [ctors'] at h;rcases h with ⟨e1, e2⟩; subst e; simp [e1, Entry.name]
  case _ h =>
    rcases h with ⟨j, h⟩
    apply ih h

theorem GlobalWf.drop_wf : ∀ n, ⊢ G -> ⊢ G.drop n := by
  intro n wf
  induction wf generalizing n
  case _ => simp; constructor
  case _ g gwf wf ih =>
  induction n
  case _ => simp; constructor; assumption; assumption
  case _ => simp; apply ih

theorem GlobalWf.drop_lookup_unique_vec :
  {v : Vec (Option Entry) n} ->
  (∀ (i : Fin n), v[i] = none) ->
  v.foldl Option.or (lookup x G) = lookup x G
| .nil, h => by simp
| .cons e tl, h =>
  have lem := h 0
  by
    simp at lem; simp_all
    apply drop_lookup_unique_vec (v := tl)
    intro i; apply h (Fin.succ i)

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
        case _ e => subst e; rw [ih] at j3; injection j3
        case _ e =>
          simp [Vec.foldr_or_val_some]
          apply Or.inr; apply And.intro;
          apply ih; grind
      case openm T b y j1 j2 =>
        simp [lookup]; split
        case _ e => subst e; rw [ih] at j2; injection j2
        case _ e => exact ih
      case odata y j1 j2 =>
        simp [lookup]; split
        case _ e => subst e; rw [ih] at j2; injection j2
        case _ e => exact ih
      case defn T b t' y j1 j2 j3 =>
        simp [lookup]; split
        case _ e => subst e; rw [ih] at j3; injection j3
        case _ e => exact ih
      case inst y T t' j1 j2 => simp [lookup]; exact ih
      case octor y T j1 j2 =>
        simp [lookup]; split
        case _ e => subst e; rw [ih] at j2; injection j2
        case _ e => exact ih

theorem lookup_weaken (wf : ⊢ (g::G)) : lookup x G = some e -> lookup x (g::G) = some e := by
  intro h; apply GlobalWf.drop_lookup_unique 1 wf h

theorem lookup_weaken_ctors_vec (wf : ⊢ (Global.data n y D ctors :: G)) (h : x ≠ y)
  : {v : Vec _ k} ->
    lookup x G = some e ->
    (∀ (i : Fin k), v[i] = none) ->
    v.foldr Option.or (lookup x G) = some e
| .nil, h1, h2 => h1
| .cons hd tl, h1, h2 => by
  have h2' := λ (i : Fin _) => h2 (Fin.succ i); simp at h2'
  have lem := lookup_weaken_ctors_vec (v := tl) wf h h1 h2'
  cases hd
  case _ => simp; apply lem
  case _ hd => replace h2 := h2 0; simp at h2

theorem lookup_weaken_ctors (wf : ⊢ (Global.data n y D ctors :: G)) (h : x ≠ y)
  : lookup x (Global.data 0 y D #() :: G) = some e ->
    lookup x (Global.data n y D ctors :: G) = some e
:= by
  intro h
  simp [lookup]; simp [lookup] at h
  split; simp_all
  case _ h1 =>
    split at h; simp_all
    apply lookup_weaken_ctors_vec wf h1 h
    intro i; simp; intro h2
    cases wf; case _ wf gwf =>
    cases gwf; case _ ctors q1 q2 q3 =>
    subst h2; grind

theorem lookup_kind_weaken (wf : ⊢ (g::G))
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

theorem lookup_kind_weaken_ctors (wf : ⊢ (Global.data n y D ctors :: G))
  : lookup_kind (Global.data 0 y D #() :: G) x = some K ->
    lookup_kind (Global.data n y D ctors :: G) x = some K
:= by
  intro h1; simp_all [lookup_kind, Option.map]
  generalize zdef : lookup x (Global.data 0 y D #() :: G) = z at *
  generalize wdef : lookup x (Global.data n y D ctors :: G) = w at *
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

theorem lookup_ctor_weaken (wf : ⊢ (g::G))
  : lookup_ctor? G c x D -> lookup_ctor? (g::G) c x D
:= by
  intro h; simp_all [lookup_ctor?, Option.map]
  generalize zdef : D.spine = z at *
  cases z; simp_all
  case _ val =>
    rcases val with ⟨z, D⟩
    simp at *
    generalize wdef : lookup x G = w
    cases w; simp_all; case _ e =>
    have lem := lookup_weaken wf wdef
    rw [lem]; simp; rw [wdef] at h; simp at h
    exact h

theorem lookup_ctor_weaken_ctors (wf : ⊢ (Global.data n y K ctors :: G))
  : lookup_ctor? (Global.data 0 y K #() :: G) c x D ->
    lookup_ctor? (Global.data n y K ctors :: G) c x D
:= by
  intro h; simp_all [lookup_ctor?, Option.map]
  generalize zdef : D.spine = z at *
  cases z; simp_all
  case _ val =>
    rcases val with ⟨z, D⟩
    simp at *
    generalize wdef : lookup x (Global.data 0 y K #() :: G) = w at *
    cases w; simp_all; case _ e =>
    cases String.decEq x y
    case _ lem =>
      have lem := lookup_weaken_ctors wf lem wdef
      rw [lem]; simp_all
    case _ lem =>
      subst lem; simp_all [lookup]
      subst wdef; simp_all [Entry.ctor?]

@[simp]
theorem ite_not_resolve [Decidable p] : ¬ p -> ite p a b = b := by
  intro h; split; exfalso; simp_all; rfl

theorem EntryWf.from_lookup_ctor1 :
  {v : Vec _ n} ->
  v.foldr Option.or d = some e ->
  d = some e ∨ (∃ (i : Fin n), v[i] = some e)
| .nil, eq => Or.inl eq
| .cons a tl, eq => by
  simp [Vec.foldr] at eq; cases eq
  case _ eq => apply Or.inr; exists 0
  case _ eq =>
    have lem := from_lookup_ctor1 eq.2
    cases lem
    case _ lem => apply Or.inl; apply lem
    case _ lem =>
      rcases lem with ⟨i, lem⟩
      apply Or.inr; exists (Fin.succ i)

theorem lookup_ctor_strengthen (wf : ⊢ (g::G))
  (hdata : Ty.data? DataConst.cls G D)
  : lookup_ctor? (g::G) .cls x D -> lookup_ctor? G .cls x D
:= by
  intro h; simp_all [lookup_ctor?]
  simp [Ty.data?] at hdata
  generalize zdef : D.spine = z at *
  cases z <;> simp at *; case _ z =>
  rcases z with ⟨z, sp⟩; simp at *
  generalize udef : lookup x (g::G) = u at *
  generalize vdef : lookup x G = v at *
  cases u <;> simp at *; case _ u =>
  cases u <;> simp [Entry.ctor?] at h; case _ x1 n1 T1 =>
  rcases T1 with ⟨m1, Ks1, m2, Ks2, n, As, R⟩; simp at h
  cases v
  case none =>
    cases g
    all_goals simp [lookup, vdef] at udef
    case _ n2 x2 K2 v =>
    split at udef <;> simp at *; case _ h2 =>
    have lem := EntryWf.from_lookup_ctor1 udef; simp at lem; clear udef
    rcases lem with ⟨i, q1, q2, q3, q4⟩
    subst q1 q2 q3
    generalize wdef : v[i] = w at *
    rcases w with ⟨w, spw⟩; simp at *; subst q4
    cases wf; case _ wf gwf =>
    cases gwf; case _ j1 j2 j3 =>
    replace j3 := j3 i w _ wdef
    rcases j3 with ⟨j3, j4, j5⟩
    cases j3; case _ j6 j7 j8 j9 j10 j11 =>
    unfold is_data at hdata
    simp [Ty.is_data] at j11
    generalize w2def : R.spine = w2 at *
    cases w2 <;> simp at *; case _ w2 =>
    rcases w2 with ⟨w2, spw2⟩; simp at *; subst h j11
    rw [j1] at hdata; simp at hdata
  case some v =>
    cases v <;> simp [Entry.ctor?] at *
    case ctor x2 n2 T2 =>
      rcases T2 with ⟨m1', Ks1', m2', Ks2', n', As', R'⟩; simp
      replace vdef := lookup_weaken wf vdef
      rw [vdef] at udef; cases udef
      apply h
    all_goals
      replace vdef := lookup_weaken wf vdef
      rw [vdef] at udef; cases udef

theorem lookup_defn_weaken (wf : ⊢ (g::G))
  : lookup_defn G x = some e -> lookup_defn (g::G) x = some e
:= by
  intro h; simp_all [lookup_defn, Option.bind]
  generalize zdef : lookup x G = z at *
  cases z; simp_all; case _ e =>
  have lem := lookup_weaken wf zdef
  rw [lem]; simp
  cases e <;> simp at *; exact h

theorem lookup_spine_type_weaken (wf : ⊢ (g::G))
  : lookup_spine_type v G x = some e -> lookup_spine_type v (g::G) x = some e
:= by
  intro h; simp_all [lookup_spine_type, Option.map]
  generalize zdef : lookup x G = z at *
  cases z; simp_all; case _ e =>
  have lem := lookup_weaken wf zdef
  rw [lem]; simp_all

theorem is_data_weaken (wf : ⊢ (g::G)) : is_data c G x -> is_data c (g::G) x := by
  intro h; simp_all [is_data, Option.map]
  generalize zdef : lookup x G = z at *
  cases z; simp_all; case _ e =>
  have lem := lookup_weaken wf zdef
  rw [lem]; simp_all

theorem is_data_weaken_ctors (wf : ⊢ (Global.data n y D ctors :: G))
  : is_data c (Global.data 0 y D #() :: G) x -> is_data c (Global.data n y D ctors :: G) x
:= by
  intro h; simp_all [is_data, Option.map]
  generalize zdef : lookup x (Global.data 0 y D #() :: G) = z at *
  cases z; simp_all; case _ e =>
  cases String.decEq x y
  case _ lem =>
    have lem := lookup_weaken_ctors wf lem zdef
    rw [lem]; simp_all
  case _ lem =>
    subst lem; simp_all [lookup, Entry.is_data]
    cases c <;> simp_all
    cases e <;> simp_all

theorem Ty.data?_global_weaken (wf : ⊢ (g::G))
  : Ty.data? c G A -> Ty.data? c (g::G) A
:= by
  intro h; simp_all [Ty.data?]
  generalize zdef : A.spine = z at *
  cases z <;> simp at *; case _ z =>
  rcases z with ⟨z, sp⟩; simp at *
  apply is_data_weaken wf h

theorem Ty.data?_global_weaken_ctors (wf : ⊢ (Global.data n y D ctors :: G))
  : Ty.data? c (Global.data 0 y D #() :: G) A -> Ty.data? c (Global.data n y D ctors :: G) A
:= by
  intro h; simp_all [Ty.data?]
  generalize zdef : A.spine = z at *
  cases z <;> simp at *; case _ z =>
  rcases z with ⟨z, sp⟩; simp at *
  apply is_data_weaken_ctors wf h

theorem Kinding.weaken_global (wf : ⊢ (g::G)) : G&Δ ⊢ A : K -> (g::G)&Δ ⊢ A : K
| var h => var h
| global h => global $ lookup_kind_weaken wf h
| arrow j1 j2 => arrow (j1.weaken_global wf) (j2.weaken_global wf)
| all j1 => all (j1.weaken_global wf)
| app j1 j2 => app (j1.weaken_global wf) (j2.weaken_global wf)
| eq j1 j2 => eq (j1.weaken_global wf) (j2.weaken_global wf)


theorem Kinding.weaken_global_ctors (wf : ⊢ (Global.data n y D ctors :: G))
  : (Global.data 0 y D #() :: G)&Δ ⊢ A : K -> (Global.data n y D ctors :: G)&Δ ⊢ A : K
| var h => var h
| global h => global $ lookup_kind_weaken_ctors wf h
| arrow j1 j2 => arrow (j1.weaken_global_ctors wf) (j2.weaken_global_ctors wf)
| all j1 => all (j1.weaken_global_ctors wf)
| app j1 j2 => app (j1.weaken_global_ctors wf) (j2.weaken_global_ctors wf)
| eq j1 j2 => eq (j1.weaken_global_ctors wf) (j2.weaken_global_ctors wf)

theorem SpineKinding.weaken_global {tst : List Global -> Ty -> Bool} (wf : ⊢ (g::G))
  (h : ∀ A, tst G A -> tst (g::G) A)
  : {T : SpineTy} -> SpineKinding v x G (tst G) T -> SpineKinding v x (g::G) (tst (g::G)) T
| ⟨m1, Ks1, m2, Ks2, n, Ts, R⟩, valid e j1 j2 j3 j4 =>
  have lem2 : v = .openm → ∀ (i : Fin n), Ty.data? DataConst.opn (g::G) Ts[i] :=
    λ e i => Ty.data?_global_weaken wf (j4 e i)
  valid e (λ i => (j1 i).weaken_global wf) (j2.weaken_global wf) (h _ j3) lem2

theorem SpineKinding.weaken_global_ctors (wf : ⊢ (Global.data n y K ctors :: G))
  : SpineKinding v x (Global.data 0 y K #() :: G) tst T ->
    SpineKinding v x (Global.data n y K ctors :: G) tst T
| valid e j1 j2 j3 j4 =>
  let j1' := λ i => (j1 i).weaken_global_ctors wf
  let j2' := j2.weaken_global_ctors wf
  let j4' := λ e i => Ty.data?_global_weaken_ctors wf (j4 e i)
  valid e j1' j2' j3 j4'

theorem PatternBinders.weaken_global (wf : ⊢ (g::G))
  : PatternBinders v G Δ m S p ζ ξ -> PatternBinders v (g::G) Δ m S p ζ ξ
| zero => zero
| succ j1 j2 e1 e2 e3 j3 =>
  let j1' := lookup_spine_type_weaken wf j1
  let j2' := λ i => (j2 i).weaken_global wf
  let j3' := j3.weaken_global wf
  succ j1' j2' e1 e2 e3 j3'

theorem CoercionProject.weaken_global (wf : ⊢ (g::G))
  : CoercionProject G Δ n T R -> CoercionProject (g::G) Δ n T R
| fst_app j1 j2  => fst_app (j1.weaken_global wf) (j2.weaken_global wf)
| snd_app j1 j2 => snd_app (j1.weaken_global wf) (j2.weaken_global wf)
| fst_arrow j => fst_arrow (j.weaken_global wf)
| snd_arrow j => snd_arrow (j.weaken_global wf)

-- TODO: fix, only try if `g` is not data
theorem Query.global_strengthen {S : Vec _ m} (wf : ⊢ (g::G))
  (h : ∀ (i : Fin m), Ty.data? DataConst.cls G S[i])
  : Query (g::G) .cls q S -> Query G .cls q S
:= by
  intro q
  induction q; apply VecTyping.nil; case _ q S x qs Ss j1 j2 ih =>
  have h' := λ i => h (Fin.succ i); simp at h'
  have lem := h 0; simp at lem
  apply VecTyping.cons _ (ih h')
  apply lookup_ctor_strengthen wf lem j1

theorem Typing.weaken_global (wf : ⊢ (g::G)) : G&Δ,Γ ⊢ t : A -> (g::G)&Δ,Γ ⊢ t : A
| var j1 j2 => var j1 (j2.weaken_global wf)
| defn j1 j2 => defn (lookup_defn_weaken wf j1) (j2.weaken_global wf)
| spctor j1 e1 e2 j2 j3 j4 j5 j6 j7 =>
  let j1' := lookup_spine_type_weaken wf j1
  let j2' := λ i => (j2 i).weaken_global wf
  let j3' := λ i => (j3 i).weaken_global wf
  let j4' := λ i => (j4 i).weaken_global wf
  let j5' := λ c e => lookup_ctor_weaken wf (j5 c e)
  let j7' := λ c i => Ty.data?_global_weaken wf (j7 c i)
  spctor j1' e1 e2 j2' j3' j4' j5' j6 j7'
| mtch (m := m) (S := S) j1 j2 j3 j4 j5 =>
  let j1' := λ i => (j1 i).weaken_global wf
  let j2' := λ i => Ty.data?_global_weaken wf (j2 i)
  let j2'' : ∀ (i : Fin (m + 1)), Ty.data? DataConst.cls G S.to[i] :=
    λ i => (j2 i) |> _root_.cast (by simp [Vec.get_to])
  let j3' := λ i => (j3 i).weaken_global wf
  let j4' := λ i => (j4 i).weaken_global wf
  let j5' := λ {q} q' => j5 (q := q) (Query.global_strengthen wf j2'' q')
  mtch j1' j2' j3' j4' j5'
| lam j1 j2 => lam (j1.weaken_global wf) (j2.weaken_global wf)
| app j1 j2 => app (j1.weaken_global wf) (j2.weaken_global wf)
| lamt j1 j2 => lamt (j1.weaken_global wf) (j2.weaken_global wf)
| appt j1 j2 e => appt (j1.weaken_global wf) (j2.weaken_global wf) e
| refl j1 => refl (j1.weaken_global wf)
| cast j1 j2 j3 e => cast (j1.weaken_global wf) (j2.weaken_global wf) (j3.weaken_global wf) e
| prj j1 j2 => prj (j1.weaken_global wf) (j2.weaken_global wf)
| allc j1 => allc (j1.weaken_global wf)
| apptc j1 j2 e1 e2 => apptc (j1.weaken_global wf) (j2.weaken_global wf) e1 e2

theorem EntryWf.weaken (wf : ⊢ (g::G))
  : EntryWf G e -> EntryWf (g::G) e
| data j => data (lookup_weaken wf j)
| ctor z K ctors i j1 e1 j2 j3 =>
  let j1' := lookup_weaken wf j1
  let j2' := j2.weaken_global (tst := λ _ => (Ty.is_data z)) wf (by simp)
  let j3' := lookup_weaken wf j3
  ctor z K ctors i j1' e1 j2' j3'
| odata j => odata (lookup_weaken wf j)
| openm j1 j2 => openm (j1.weaken_global (tst := λ _ _ => true) wf (by simp)) (lookup_weaken wf j2)
| defn j1 j2 j3 => defn (j1.weaken_global wf) (j2.weaken_global wf) (lookup_weaken wf j3)
| octor j1 j2 => octor (j1.weaken_global wf (λ _ => Ty.data?_global_weaken wf)) (lookup_weaken wf j2)

theorem Vec.option_lemma1 :
  {v : Vec (Option α) n} ->
  (∀ (j : Fin n), v[j] = none) ->
  v.foldl Option.or (some e) = some e
| .nil, h => by simp
| .cons x xs, h => by
  have lem := λ (j : Fin _) => h j.succ; simp at lem
  have ih := Vec.option_lemma1 (e := e) (v := xs) lem
  simp; apply ih

theorem Vec.option_lemma2 :
  {v : Vec (Option α) n} ->
  (v[i] = some e) ->
  (∀ (j : Fin n), ¬j = i → v[j] = none) ->
  v.foldl Option.or none = some e
| .nil, h1, h2 => Fin.elim0 i
| .cons x xs, h1, h2 => by
  cases i using Fin.cases <;> simp at *
  case zero =>
    subst h1
    replace h2 := λ (j : Fin _) => h2 j.succ (by grind); simp at h2
    apply Vec.option_lemma1 h2
  case succ i =>
    have lem1 := h2 0 (by grind); simp at lem1; subst lem1
    replace h2 := λ (j : Fin _) (e : j ≠ i) => h2 j.succ (by grind); simp at h2
    apply option_lemma2 (v := xs) h1 h2

theorem EntryWf.from_lookup_ctor2 :
  {v : Vec (Option Entry) n} ->
  (∃ (i : Fin n), v[i] = some e ∧ ∀ j ≠ i, v[j] = none) ->
  v.foldr Option.or none = some e
| .nil, ⟨i, h1, h2⟩ => Fin.elim0 i
| .cons a tl, ⟨i, h1, h2⟩ => by
  cases i using Fin.cases <;> simp at *
  case zero =>
    subst h1
    replace h2 := λ (j : Fin _) => h2 j.succ (by grind); simp at h2
    simp
  case succ i =>
    have lem := h2 0 (by grind); simp at lem; subst lem
    replace h2 := λ (j : Fin _) (e : j ≠ i) => h2 j.succ (by grind); simp at h2
    apply Or.inr; simp; apply EntryWf.from_lookup_ctor2; exists i

theorem EntryWf.from_lookup :
  ⊢ G ->
  lookup x G = some e ->
  EntryWf G e
:= by
  intro wf h
  fun_induction lookup
  any_goals try
    case _ ih =>
      cases wf; case _ h2 wf =>
      apply weaken
      apply ListGlobalWf.cons wf h2
      apply ih h2 h
  case _ => cases h
  case _ =>
    cases h; apply EntryWf.data
    simp [lookup]
  case _ n y K ctors tl ctors' h1 ih1 =>
    have wf' := wf
    cases wf; case _ wf gwf =>
    cases gwf; case _ h2 h3 h4 =>
    cases (EntryWf.from_lookup_ctor1 h)
    case _ lem => apply EntryWf.weaken wf' (ih1 wf lem)
    case _ lem =>
      rcases lem with ⟨i, lem⟩
      clear h; subst ctors'; simp at lem
      rcases lem with ⟨e1, e2⟩; subst e1; simp at *
      generalize zdef : ctors[i] = z
      rcases z with ⟨z, A⟩
      replace h4 := h4 i z A zdef
      rw [zdef] at e2; simp at e2; subst e2
      rcases h4 with ⟨q1, q2, q3⟩
      apply EntryWf.ctor y K ctors
      simp [lookup]; exact zdef
      apply SpineKinding.weaken_global_ctors wf' q1
      simp [lookup]; split; simp_all; rw [q3]
      apply EntryWf.from_lookup_ctor2; simp
      exists i; rw [zdef]; simp
      intro j j1 j2
      replace h3 := h3 j i j1
      subst j2; grind
  case _ =>
    cases h; apply EntryWf.odata
    simp [lookup]
  case _ =>
    have wf' := wf
    cases h; cases wf; case _ wf h =>
    cases h; case _ j1 j2 =>
    apply EntryWf.openm
    apply SpineKinding.weaken_global (tst := λ _ _ => true) wf' (by simp) j2
    simp [lookup]
  case _ =>
    have wf' := wf
    cases h; cases wf; case _ wf h =>
    cases h; case _ j1 j2 =>
    apply EntryWf.defn
    apply Kinding.weaken_global wf' j1
    apply Typing.weaken_global wf' j2
    simp [lookup]
  case _ =>
    have wf' := wf
    cases h; cases wf; case _ wf h =>
    cases h; case _ j1 j2 =>
    apply EntryWf.octor
    apply SpineKinding.weaken_global wf' _ j2
    intro A h; apply Ty.data?_global_weaken wf' h
    simp [lookup]

theorem EntryWf.from_lookup_defn :
  ⊢ G ->
  lookup_defn G x = some ⟨t, T⟩ ->
  EntryWf G (.defn x t T)
:= by
  intro h1 h2
  simp [lookup_defn, Option.bind] at h2
  generalize zdef : lookup x G = z at *
  cases z; simp_all; case _ e =>
  have lem := EntryWf.from_lookup h1 zdef
  simp at h2; cases e <;> simp at h2
  rcases h2 with ⟨e1, e2⟩; subst e1 e2
  have lem2 := lookup_name_agrees zdef
  simp [Entry.name] at lem2; subst lem2
  apply lem

theorem GlobalWf.index_instance {i : Nat} :
  ⊢ G ->
  G[i]? = some (.inst x p b) ->
  GlobalWf G (.inst x p b)
:= by
  intro wf h2
  induction G generalizing i; simp at h2
  case _ hd tl ih =>
    cases i <;> simp at h2
    case _ =>
      subst h2; cases wf; case _ wf gwf =>
      have gwf' := gwf
      cases gwf; case _ e _ j1 j2 j3 =>
      have wf' := ListGlobalWf.cons gwf' wf
      apply GlobalWf.inst
      apply lookup_weaken wf' j1
      apply e
      apply PatternBinders.weaken_global wf' j2
      apply Typing.weaken_global wf' j3
    case _ =>
      cases wf; case _ wf gwf =>
      replace ih := ih wf h2
      cases ih; case _ e _ j1 j2 j3 =>
      have wf' := ListGlobalWf.cons gwf wf
      apply GlobalWf.inst
      apply lookup_weaken wf' j1
      apply e
      apply PatternBinders.weaken_global wf' j2
      apply Typing.weaken_global wf' j3

theorem lookup_append_some {G1 G2 : List Global} {e : Entry} (wf : ⊢ (G1 ++ G2)): -- needs wf in data constructor case
  Core.lookup x (G1 ++ G2) = some e ->
  Core.lookup x G1 = some e ∨ (Core.lookup x G1 = none ∧ Core.lookup x G2 = some e)
:= by
  intro h1
  induction G1 generalizing G2 x
  · apply Or.inr;
    simp [Core.lookup] at *;
    have lem : [] ++ G2 = G2 := by apply List.nil_append
    apply h1
  case _ hd tl ih => -- data
    have leme : hd :: tl ++ G2 = hd :: (tl ++ G2) := by apply List.cons_append
    rw[leme] at h1;
    cases wf; case _ wftl wfhd =>
    cases hd <;> simp [lookup] at h1
    case _ n s k ctors =>
      cases wfhd; case _ c1 c2 c3 =>
      split at h1
      case _ e => subst e; simp at h1; subst e; apply Or.inl; simp [lookup]
      case _ =>
        have lem : (x = s) = False := by grind
        simp [lookup, ite_cond_eq_false (h := lem)]
        replace h1 := Vec.foldr_or h1
        cases h1
        case _ h =>
          rcases h with ⟨i, h⟩; apply Or.inl;
          replace c3 := c3 i ctors[i].1 ctors[i].2 rfl
          rcases c3 with ⟨c3a, c3b, c3c⟩;
          simp at h; rw[<-h.1] at c3c; simp [lookup_append_none] at c3c; rcases c3c with ⟨c3c, c3d⟩
          rw [c3c]; simp [Vec.foldr_or_none_default]; exists i; apply And.intro; apply h
          intro j hi; rw[h.1]; apply c2 i j; grind
        case _ h1 =>
          replace ih := ih wftl h1.2
          cases ih
          case _ e =>
            rcases h1 with ⟨h1, h2⟩; apply Or.inl; simp [e];
            simp [Vec.foldr_or_val_some]; apply Or.inr
            generalize zdef : Vec.map (fun (x_1 : (String × Core.SpineTy) × Nat) =>
                       if x = x_1.1.fst then some (Entry.ctor x_1.1.fst x_1.snd x_1.1.snd) else none) ctors.zipIdx = z at h1
            intro i h;
            have lem : z[i] = z[i] := by rfl
            conv at lem  =>
               lhs
               rw[<-zdef]
            simp [h] at lem;
            replace h1 := h1 z[i] Vec.getElem_mem; simp [<-lem] at h1
          case _ ih =>
            rcases ih with ⟨ih1, ih2⟩; rw[ih1];
            apply Or.inr; apply And.intro; simp [Vec.foldr_or_val_eq_none];
            · intro v v_in_vs; clear lem; clear c1; clear c2
              replace v_in_vs := Vec.getElem_of_mem v_in_vs
              rcases v_in_vs with ⟨i, v_in_vs⟩; simp at v_in_vs;
              replace c3 := c3 i ctors[i].fst ctors[i].snd rfl
              split at v_in_vs;
              subst x; simp at *; subst v; rcases c3 with ⟨_, _, c3⟩; exfalso;
              simp [c3] at h1;
              symm; apply v_in_vs
            · apply ih2
    all_goals try (case _ s _ => -- odata, openm
      split at h1;
      case _ e => subst e; simp at h1; subst e; apply Or.inl; simp [lookup]
      case _ =>
        have lem : (x = s) = False := by grind
        simp [lookup, ite_cond_eq_false (h := lem)]
        apply ih wftl h1)
    case _ s _ _ => -- defn, inst
      cases wfhd;
      split at h1;
      case _ e => subst e; simp at h1; subst e; apply Or.inl; simp [lookup]
      case _ =>
        have lem : (x = s) = False := by grind
        simp [lookup, ite_cond_eq_false (h := lem)]
        apply ih wftl h1
    case _ s _ _ => -- inst
        simp [lookup]
        apply ih wftl h1

theorem lookup_append_some_iff {G1 G2 : List Global} {e : Entry} (wf : ⊢ (G1 ++ G2)): -- needs wf in data constructor case
  Core.lookup x (G1 ++ G2) = some e <->
  Core.lookup x G1 = some e ∨ (Core.lookup x G1 = none ∧ Core.lookup x G2 = some e)
:= ⟨lookup_append_some wf, lookup_append_some_mpr⟩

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
