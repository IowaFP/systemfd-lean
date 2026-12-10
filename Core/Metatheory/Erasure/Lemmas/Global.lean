import Core.Global
import Core.Term
import Core.Typing
import Core.Metatheory.Global
import Core.Reduction
import Core.Untyped
import Core.Metatheory.Erasure.Definition

open Lilac
open LeanSubst

namespace Core

theorem GlobalEnv.lookup_singleton_some_eq :
  lookup x1 [.defn y a1 t1] = some (.defn x2 a2 t2)
  → x1 = y ∧ x1 = x2 ∧ a1 = a2 ∧ t1 = t2 := by
  unfold lookup
  intros h
  split at h
  grind only [= Option.pure_apply]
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
        case _ => grind =>
          instantiate only [= Vec.index_into_map]
          cases #0d44
      case _ => grind only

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
  grind only
| .inst .. => by
  intros h
  rw[GlobalEnv.lookup_inst_none] at h
  contradiction
| .octor .. | .openm ..  | .odata .. => by
  intros h
  unfold lookup at h
  split at h <;> try (first | simp at h | contradiction)

theorem GlobalEnv.lookup_nomatch :
  lookup x [.defn y a t] = none → x ≠ y := by 
  intros h hxy
  subst hxy
  simp[lookup] at h

theorem lookup_erasure_ty_none : {g : Global} →
  ‖g‖  = .erased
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
      grind only [= Vec.index_into_map]
    case _ h2 => grind only
| .defn .. => by intros h; contradiction 
| .inst .. | .odata .. | .octor .. | .openm  .. => by intros; simp[lookup]

theorem lookup_erasure_singleton_some :
  lookup x [g] = some (.defn y a t)
  → Untyped.lookup x [‖g‖] = some (.defn y ‖t‖) := by
    intros h
    cases g with
    | defn s t' =>
      simp[Erasure.erase, Global.erase]
      let ⟨hx1y, hx12, ha12, ht12⟩ := GlobalEnv.lookup_singleton_some_eq h
      rw[←hx12, ←hx1y, ht12]
      simp
    | inst => simp[lookup] at h
    | data _ z _ ctors=>
      have hxy := GlobalEnv.lookup_singleton_data_elim h
      rw[hxy]
      cases ctors with 
      | nil => try simp[lookup] at h
      | cons _ ctl => 
        simp[lookup] at h
        by_cases hxz : x = z
        · simp[hxz] at h
        · simp[hxz, Vec.foldr_or_val_some] at h
    | odata | openm | octor => simp[lookup] at h

theorem lookup_erasure_singleton_none :
 lookup x [g] = none
  → Untyped.lookup x [‖g‖] = none
  := by
    intros h
    unfold Untyped.lookup
    split <;> try simp
    case h_2 _ y t _ heq => 
      injection heq with head_eq tail_eq
      simp[Erasure.erase, Global.erase] at head_eq
      split
      case _ hxy =>
        exfalso
        cases g <;> try contradiction
        simp at head_eq
        let ⟨h1, _⟩ := head_eq
        rw[h1, ←hxy] at h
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
  → Untyped.lookup x ‖G‖ 
    = some (Untyped.Entry.defn x ‖t‖) := by
  intro h1
  rcases G with _ | ⟨h, ts⟩
  contradiction
  rw[← List.singleton_append]
  rw[← List.singleton_append] at h1
  have h2 := (Core.lookup_append_some wf h1)
  rcases h2
  case _ heq => 
    have heq' := lookup_erasure_singleton_some heq
    rw[←(Untyped.lookup_singleton_elim heq')] at heq'
    apply Untyped.lookup_append_weaken_right heq'
  case _ h3 => 
    let ⟨h3l, h3r⟩ := h3; clear h3
    rw[erasure_lst_app, erasure_lst_single]
    rw[Untyped.lookup_append_weaken_left [‖h‖]  (lookup_erasure_singleton_none h3l)]
    rw[←lookup_erasure (wf_weaken wf) h3r]

-- TODO: avoid cases by matching on *G*,
-- JUST the List, not the globals
theorem GlobalEnv.erasure_ty (wf : ⊢ G) :
  lookup_defn G x = some (A, t)
  → Untyped.lookup_defn ‖G‖ x = ‖t‖  := by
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
  exists .defn x ‖t‖ 
  apply And.intro
  apply lookup_erasure wf h1
  rfl

theorem GlobalEnv.erasure_some_inst {G : GlobalEnv} {i : Nat} :
  G[i]? = some (Global.inst x p b) →
  ‖G[i]?‖ = some (Untyped.Global.inst x ‖p‖ ‖b‖) := by 
    induction G <;> try simp  
    case _ head tail ih =>
      intros h
      simp[Erasure.erase, Global.erase, h]
