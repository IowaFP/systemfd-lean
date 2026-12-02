import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped
import Core.Metatheory.Erasure.Definition

open Lilac
open LeanSubst
open List

namespace Core

theorem GlobalEnv.lookup_singleton_some_eq :
  lookup x1 [.defn y a1 t1] = some (.defn x2 a2 t2)
  → x1 = y ∧ x1 = x2 ∧ a1 = a2 ∧ t1 = t2 := by
  unfold lookup
  intros h
  split at h
  grind
  contradiction

theorem GlobalEnv.lookup_inst_none :
  lookup x [.inst s pm t] = none := by simp[lookup]

theorem GlobalEnv.lookup_data_vec_elim :
  x ≠ z 
  → lookup x [Global.data n z K ctors] = some (.defn y a t)
  → x = y := by 
    intros hxz hl
    simp[lookup] at hl
    split at hl
    case _ => contradiction
    case _ =>
      have hf := hl
      rw[Vec.foldr_or_val_some] at hf
      cases hf
      case _ hi => 
        obtain ⟨i, hil, hij⟩ := hi 
        rw[←hil] at hl
        simp at hl
        split at hl
        case _ hxi => 
          rw[hxi] at hil
          simp at hil
        case _ => grind
      case _ => grind

theorem GlobalEnv.lookup_singleton_data_elim :
  lookup x [Global.data n z K ctors] = some (.defn y a t)
  → x = y := by 
    intros h
    have h' := h
    simp[lookup] at h
    split at h
    case _ =>
      injection h
      contradiction
    case _ hxz => 
      apply GlobalEnv.lookup_data_vec_elim hxz h'

theorem GlobalEnv.lookup_singleton_elim : {g : Global} →
  lookup x [g] = some (.defn y a t)
  → x = y
| .data n z K ctors => by apply GlobalEnv.lookup_singleton_data_elim
| .defn .. => by
  intros h
  have _ := GlobalEnv.lookup_singleton_some_eq h
  grind
| .inst .. => by
  intros h
  rw[GlobalEnv.lookup_inst_none] at h
  contradiction
| .octor .. | .openm .. | .odata .. => by
  intros h
  unfold lookup at h
  split at h <;> try (first | simp at h | contradiction)

theorem GlobalEnv.lookup_nomatch :
  lookup x [.defn y a t] = none → x ≠ y := by 
  intros h hxy
  subst hxy
  simp[lookup] at h

theorem lookup_erasure_ty_none : {g : Global} →
  (⟦g⟧ : Untyped.Global) = .erased
  → lookup x [g] ≠ some (.defn y a t)
| .data _ _ _ ctors => by
  intros h
  simp[lookup]
  split <;> try simp
  case _ =>
    cases ctors <;> try simp
    intros ha h1
    have h2 := Vec.foldr_or_val_some.mp h1
    cases h2 <;> try simp
    case _ h2 => 
      obtain ⟨i, h2⟩ := h2
      have ⟨h3, h4⟩ := h2
      grind
    case _ h2 => grind
| .defn .. => by intros h; contradiction 
| .inst .. | .odata .. | .octor .. | .openm  .. => by intros; simp[lookup]

theorem lookup_erasure_singleton_some : {g : Global}
 → lookup x [g] = some (.defn y a t)
  → Untyped.lookup x [⟦g⟧] = some (.defn y ⟦t⟧)
| .defn .. => by
  intros h
  unfold Untyped.lookup
  split <;> try contradiction
  repeat sorry
| _ => sorry
    -- intros h
    -- cases g
    -- repeat sorry
    -- intros h
    -- unfold Untyped.lookup
    -- split
    -- case _ => contradiction
    -- case _ _ _ _ _ heq => 
    --   simp
    --   rw[GlobalEnv.lookup_singleton_elim]
    --   let ⟨hx1y, hx12, ha12, ht12⟩ := GlobalEnv.lookup_singleton_some_eq h
    --   apply And.intro
    --   exact hx1y
    --   apply And.intro
    --   rw[←hx1y, hx12]
    --   rw[ht12]
    -- case _ _ _ _ _ heq => 
    --   rw[GlobalEnv.lookup_singleton_elim h]
    --   have he : ⟦g⟧ = .erased := by 
    --     sorry
        -- cases g <;> try simp <;> try grind
    -- case h_3 g' hp1 hp2 =>
    --   rw[GlobalEnv.lookup_singleton_elim h] at h
    --   have he : ⟦g⟧ = .erased := by 
    --     cases g <;> try simp <;> try grind
    --   exfalso
    --   apply lookup_erasure_ty_none he h

theorem Global.erasure_defn_str :
  ⟦Global.defn y' a t'⟧ = .defn y t
  → y' = y := by 
    sorry


theorem Global.erasure_defn_inj : {g : Global} →
  ⟦g⟧ = .defn y t
  → ∃ a t', g = .defn y a t'
| .defn y' a t' => by
  intros h
  exists a, t'
  simp
  apply Global.erasure_defn_str h
| _ => sorry

theorem lookup_erasure_singleton_none :
 lookup x [g] = none
  → Untyped.lookup x [⟦g⟧] = none
  := by
    intros h
    unfold Untyped.lookup
    split <;> try simp
    case h_2 _ y t _ heq => 
      injection heq with head_eq tail_eq
      split
      case _ hxy =>
        have hg := Global.erasure_defn_inj head_eq
        obtain ⟨_, t', hg⟩ := hg
        rw[hg, ←hxy] at h
        simp[lookup] at h
      rw[←tail_eq]
      simp
    case h_3 _ _ _ _ heq => 
      injection heq with _ tail_eq
      rw[←tail_eq]
      simp

theorem wf_weaken (wf : ⊢ (h :: ts)) : ⊢ ts := by 
  cases wf
  case cons wf _ => apply wf

theorem lookup_erasure (wf : ⊢ G) :
  lookup x G = some (Entry.defn y a t)
  → Untyped.lookup x (map Global.erase G)
    = some (Untyped.Entry.defn x ⟦t⟧) := by
  intro h1
  rcases G with _ | ⟨h, ts⟩
  contradiction
  rw[← List.singleton_append]
  rw[← List.singleton_append] at h1
  have h2 := (Core.lookup_append_some wf h1)
  rcases h2
  case _ heq => 
    rw [List.singleton_append, List.map_cons]
    have heq' := lookup_erasure_singleton_some heq
    rw[←(Untyped.lookup_singleton_elim heq')] at heq'
    apply Untyped.lookup_append_weaken_right heq'
  case _ h3 => 
    let ⟨h3l, h3r⟩ := h3; clear h3
    rw [List.singleton_append, List.map_cons]
    rw [←List.singleton_append]
    let G := map Global.erase ts
    rw[Untyped.lookup_elim_left G (lookup_erasure_singleton_none h3l)]
    rw[←lookup_erasure (wf_weaken wf) h3r]

-- TODO: avoid cases by matching on *G*,
-- JUST the List, not the globals
theorem GlobalEnv.erasure_ty (wf : ⊢ G) :
  lookup_defn G x = some (A, t)
  → Untyped.lookup_defn ⟦G⟧ x = ⟦t⟧ := by
  intro h
  simp[lookup_defn] at h
  simp[Option.bind_eq_some_iff] at h
  rcases h with ⟨e, h1, h2⟩
  cases e <;> (
    rename_i a t;
    try rename_i y;
    try simp at h2
  )
  rcases h2 with ⟨e1, e2⟩
  subst e1 e2
  simp[Untyped.lookup_defn, Option.bind_eq_some_iff]
  exists .defn x ⟦t⟧
  apply And.intro
  apply lookup_erasure wf h1
  rfl

-- theorem erasure_well_def (wf : ⊢ G)

