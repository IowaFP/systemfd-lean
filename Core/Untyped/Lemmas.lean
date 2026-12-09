import Core.Untyped.Definition

namespace Untyped

theorem lookup_append_weaken_right :
  Untyped.lookup x G1 = some e → Untyped.lookup x (G1++G2) = some e := by
  intro h
  induction G1
  simp[Untyped.lookup] at h
  case _ head tail ih =>
    cases head; simp
    · simp [Untyped.lookup] at h; split at h <;> try simp at h
      case _ e => subst x; simp; apply h
      case _ e =>
        simp [e];
        apply ih h
    case _ m s pm t => 
      simp [Untyped.lookup]
      simp [Untyped.lookup] at h
      exact ih h
    case _=> 
      simp [Untyped.lookup]
      simp [Untyped.lookup] at h
      exact ih h

theorem GlobalEnv.lookup_singleton_some_eq :
  lookup x1 [.defn y t1] = some (.defn x2 t2)
  → x1 = y ∧ x1 = x2 ∧ t1 = t2 := by
  unfold lookup
  intros h
  split at h
  grind only [= Option.pure_apply]
  contradiction

theorem lookup_singleton_elim : {g : Global} →
  Untyped.lookup x [g] = some (.defn y t)
  → x = y
| .defn .. => by
  intros h
  have _ := GlobalEnv.lookup_singleton_some_eq h
  grind only
| .inst .. => by
  intros h
  simp[lookup] at h
| .erased => by
  intros h
  unfold lookup at h
  contradiction

theorem lookup_append_weaken_left (G1 : List Untyped.Global) :
  Untyped.lookup x G1 = none
  → Untyped.lookup x (G1++G2) = Untyped.lookup x G2
  := by
    intros h
    induction G1 <;> try simp
    case _ hd _ ih =>
      cases hd <;> try simp[ih h]
      case _ y t =>
        simp[lookup]
        split
        · rename_i hxy
          simp[hxy] at h
        · rename_i hxy 
          simp[hxy] at h
          exact ih h
        
