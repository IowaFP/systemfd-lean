import Core.Ty
import Core.Term
import Core.Typing
import Core.Metatheory.Inversion

import Core.Infer.Kind
import Core.Infer.KindSound
import Core.Util
import Common.Vec

open LeanSubst

namespace Core.Ppcc

def Term.sym (K : Kind) : Term := Λ[K]Λ[K] λ[t#1 ~[K]~ t#0] (.cast (t#0 ~[K]~ t#2) #0 (refl! t#1))
def Term.seq (K : Kind) : Term := Λ[K]Λ[K]Λ[K] λ[t#2 ~[K]~ t#1] λ[t#1 ~[K]~ t#0] .cast (t#3 ~[K]~ t#0) #0 #1


def EqGraph.symm (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv) (t : Term) (K : Kind) (T1 T2 : Ty) (j : G&Δ, Γ ⊢ t : (T1 ~[K]~ T2)) :
  (t : Term) ×' (G&Δ, Γ ⊢ t : (T2 ~[K]~ T1)) := ⟨(((Term.sym K) •[T1]) •[T2]) • t,
  by unfold Term.sym;
     apply Typing.app (A := T1 ~[K]~ T2)
     · have lem := terms_have_star_types wf j
       cases lem; case _ lem1 lem2 =>
       apply Typing.appt (K := K) (P := (T1⟨Ren.succ Ty⟩ ~[K]~ t#0) -:> (t#0 ~[K]~ T1⟨Ren.succ Ty⟩));
       · apply Typing.appt (K := K) (P := ∀[K] ((t#1 ~[K]~ t#0) -:> (t#0 ~[K]~ t#1)))
         · apply Typing.lamt;
           · apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
             · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
             · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
           · apply Typing.lamt;
             · apply Kinding.all; apply Kinding.arrow;
               · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
               · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
             · apply Typing.lam
               · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
               · apply Typing.cast (K := K) (R' := t#0 ~[K]~ t#0⟨Ren.succ Ty⟩)
                 · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                 · apply Typing.var; simp; apply And.intro; rfl; rfl
                   apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                 · simp; apply Typing.refl; apply Kinding.var; simp
                 · simp
         · apply lem1
         · simp
       · apply lem2
       · simp
     · apply j⟩

theorem succ_succ_subst_lemma {TA TB : Ty} :
  TA⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩[(su TB :: Subst.id Ty).lift] = TA⟨Ren.succ Ty⟩
  := by
    simp;
    rw[Subst.compose_ren_left]; simp;
    generalize σdef : (({ inner := fun n => re (n + 1) }) : LeanSubst.Subst Ty) = σ at *;
    generalize rdef : Ren.succ Ty = r at *
    have lem : r.to = σ := by
      rw[<-rdef]; rw[<-σdef]
      simp; unfold Subst.succ; simp
    have lem2 := Subst.apply_stable lem (S := Ty) (T := Ty)
    unfold SubstMap.smap; unfold instSubstMapTy;
    unfold RenMap.rmap; unfold instRenMapTy; simp;
    unfold SubstMap.smap at lem2; unfold instSubstMapTy at lem2;
    unfold RenMap.rmap at lem2; unfold instRenMapTy at lem2; simp at lem2;
    rw[lem2]

theorem succ_succ_succ_subst_lemma {A1 A2 : Ty} :
 A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩[(su A2 :: Subst.id Ty).lift.lift] = A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩
 := by
 simp
 rw[Subst.compose_ren_left]; simp;
 generalize σdef : (({ inner := fun n => re (n + 1 + 1) }) : LeanSubst.Subst Ty) = σ at *;
 generalize rdef : Ren.succ Ty ∘ Ren.succ Ty = r at *
 have lem : r.to = σ := by
   rw[<-rdef]; rw[<-σdef]
   simp; unfold Subst.succ; unfold Subst.compose; simp
 have lem2 := Subst.apply_stable lem (S := Ty) (T := Ty)
 unfold SubstMap.smap; unfold instSubstMapTy;
 unfold RenMap.rmap; unfold instRenMapTy; simp;
 unfold SubstMap.smap at lem2; unfold instSubstMapTy at lem2;
 unfold RenMap.rmap at lem2; unfold instRenMapTy at lem2; simp at lem2;
 rw[lem2]



def EqGraph.seq (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv)
  (t1 t2: Term) (K : Kind) (TA TB TC : Ty) (j1 : G&Δ, Γ ⊢ t1 : (TA ~[K]~ TB)) (j2 : G&Δ, Γ ⊢ t2 : (TB ~[K]~ TC)) :
  (t : Term) ×' (G&Δ, Γ ⊢ t : (TA ~[K]~ TC)) := ⟨((((Term.seq K •[TA]) •[TB]) •[TC]) • t1) • t2, by
  unfold Term.seq
  have lem1 := terms_have_star_types wf j1
  cases lem1; case _ lemA lemB =>
  have lem2 := terms_have_star_types wf j2
  cases lem2; case _ lemC =>
  apply Typing.app (A := TB ~[K]~ TC)
  · apply Typing.app (A := TA ~[K]~ TB)
    · apply Typing.appt (K := K)
        (P := (TA⟨Ren.succ Ty⟩ ~[K]~ TB⟨Ren.succ Ty⟩) -:> (TB⟨Ren.succ Ty⟩ ~[K]~ t#0) -:> (TA⟨Ren.succ Ty⟩ ~[K]~ t#0))
      · apply Typing.appt (K := K)
           (P := ∀[K]((TA⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[K]~ t#1) -:> (t#1 ~[K]~ t#0) -:> (TA⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[K]~ t#0)))
        · apply Typing.appt (K := K) (P := ∀[K] ∀[K] (t#2 ~[K]~ t#1) -:> ((t#1 ~[K]~ t#0) -:> (t#2 ~[K]~ t#0)))
          · apply Typing.lamt
            · apply Kinding.all; apply Kinding.all; apply Kinding.all;
              apply Kinding.arrow;
              · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
              · apply Kinding.arrow;
                · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
            · apply Typing.lamt
              · apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                · apply Kinding.arrow;
                  · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                  · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
              · apply Typing.lamt
                · apply Kinding.all; apply Kinding.arrow;
                  · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                  · apply Kinding.arrow;
                    · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                    · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                · apply Typing.lam
                  · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                  · apply Typing.lam
                    · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                    · apply Typing.cast (K := K) (A := t#1) (B := t#0)
                      apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                      apply Typing.var; simp;
                      · apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                      · apply Typing.var; simp; simp;
                        apply Kinding.eq; apply Kinding.var; simp; apply Kinding.var; simp
                      · simp
          · apply lemA
          · simp

        · apply lemB
        · rw[Ty.subst_all, Ty.subst_arr, Ty.subst_eq, Ty.subst_var, succ_succ_subst_lemma];
          rw[Ty.subst_arr, Ty.subst_eq, Ty.subst_eq]; rw[succ_succ_subst_lemma]; simp

      · apply lemC
      · simp

    · apply j1
  · apply j2⟩


def Term.app_prj_fst (KA KB : Kind) : Term := Λ[KA -:> KB]Λ[KA -:> KB]Λ[KA]Λ[KA] λ[(t#3 • t#1) ~[KB]~ (t#2 • t#0)] prj[0] #0
def Term.app_prj_snd (KA KB : Kind) : Term := Λ[KA -:> KB]Λ[KA -:> KB]Λ[KA]Λ[KA] λ[(t#3 • t#1) ~[KB]~ (t#2 • t#0)] prj[1] #0

def EqGraph.app_prj_fst (G : GlobalEnv) (Δ : KindEnv) (Γ : TyEnv) (t : Term) (KA KB : Kind) (A1 A2 B1 B2 : Ty)
  (jA1 : G&Δ ⊢ A1 : (KA -:> KB)) (jA2 : G&Δ ⊢ A2 : (KA -:> KB))
  (jB1 : G&Δ ⊢ B1 : KA) (jB2 : G&Δ ⊢ B2 : KA)
  (j : G&Δ, Γ ⊢ t : ((A1 • B1) ~[KB]~ (A2 • B2))) : (t : Term) ×' (G&Δ, Γ ⊢ t : (A1 ~[KA -:> KB]~ A2)) :=
    ⟨(((((Term.app_prj_fst KA KB) •[A1]) •[A2]) •[B1]) •[B2]) • t
    , by simp only [Term.app_prj_fst];
         apply Typing.app (A := ((A1 • B1) ~[KB]~ (A2 • B2)))
         · apply Typing.appt (K := KA) (P := ((A1⟨Ren.succ Ty⟩ • B1⟨Ren.succ Ty⟩) ~[KB]~ A2⟨Ren.succ Ty⟩ • t#0) -:> ((A1⟨Ren.succ Ty⟩ ~[KA -:> KB]~ A2⟨Ren.succ Ty⟩)))
           · apply Typing.appt (K := KA)
              (P := ∀[KA]((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#1) ~[KB]~ A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#0) -:> ((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[KA -:> KB]~ A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩)))
             · apply Typing.appt (K := KA -:> KB)
                 (P := ∀[KA]∀[KA]((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#1) ~[KB]~ t#2 • t#0) -:> ((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[KA -:> KB]~ t#2)))
               · apply Typing.appt (K := KA -:> KB)
                   (P := ∀[KA -:> KB]∀[KA]∀[KA]((t#3 • t#1) ~[KB]~ t#2 • t#0) -:> ((t#3 ~[KA -:> KB]~ t#2)))
                 · apply Typing.lamt
                   · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.all;
                     apply Kinding.arrow;
                     · apply Kinding.eq <;>
                       (apply Kinding.app;
                        · apply Kinding.var; simp; rfl
                        · apply Kinding.var; simp)
                     · apply Kinding.eq; repeat (apply Kinding.var; simp)
                   · apply Typing.lamt
                     · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                       · apply Kinding.eq <;>
                         (apply Kinding.app;
                          · apply Kinding.var; simp; rfl
                          · apply Kinding.var; simp)
                       · apply Kinding.eq; repeat (apply Kinding.var; simp)
                     · apply Typing.lamt
                       · apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                         · apply Kinding.eq <;>
                             (apply Kinding.app;
                              · apply Kinding.var; simp; rfl
                              · apply Kinding.var; simp)
                         · apply Kinding.eq; repeat (apply Kinding.var; simp)
                       · apply Typing.lamt
                         · apply Kinding.all; apply Kinding.arrow;
                           · apply Kinding.eq <;>
                             (apply Kinding.app;
                              · apply Kinding.var; simp; rfl
                              · apply Kinding.var; simp)
                           · apply Kinding.eq; repeat (apply Kinding.var; simp)
                         · apply Typing.lam
                           · apply Kinding.eq <;>
                               (apply Kinding.app;
                                · apply Kinding.var; simp; rfl
                                · apply Kinding.var; simp)
                           · apply Typing.prj (n := 0) (T := ((t#3 • t#1) ~[KB]~ t#2 • t#0))
                             · apply Typing.var; simp; apply Kinding.eq <;>
                               (apply Kinding.app;
                                · apply Kinding.var; simp; rfl
                                · apply Kinding.var; simp)
                             · apply CoercionProject.fst_app
                               · apply Kinding.var; simp
                               · apply Kinding.var; simp
                 · apply jA1
                 · simp
               apply jA2
               · rw[Ty.subst_all, Ty.subst_all, Ty.subst_arr, Ty.subst_eq, Ty.subst_app, Ty.subst_eq];
                 rw[succ_succ_succ_subst_lemma]; simp
             apply jB1
             rw[Ty.subst_all, Ty.subst_arr, Ty.subst_eq, Ty.subst_app, succ_succ_subst_lemma];
             rw[Ty.subst_eq, succ_succ_subst_lemma]; rw[succ_succ_subst_lemma];
             rw[Ty.subst_app, Ty.subst_var]; rw[succ_succ_subst_lemma]; simp
           · apply jB2
           · simp
         · apply j
    ⟩


 def EqGraph.app_prj_snd (G : GlobalEnv) (Δ : KindEnv) (Γ : TyEnv) (t : Term) (KA KB : Kind) (A1 A2 B1 B2 : Ty)
  (jA1 : G&Δ ⊢ A1 : (KA -:> KB)) (jA2 : G&Δ ⊢ A2 : (KA -:> KB))
  (jB1 : G&Δ ⊢ B1 : KA) (jB2 : G&Δ ⊢ B2 : KA)
  (j : G&Δ, Γ ⊢ t : ((A1 • B1) ~[KB]~ (A2 • B2))) : (t : Term) ×' (G&Δ, Γ ⊢ t : (B1 ~[KA]~ B2)) :=
    ⟨(((((Term.app_prj_snd KA KB) •[A1]) •[A2]) •[B1]) •[B2]) • t
    , by simp only [Term.app_prj_snd];
         apply Typing.app (A := ((A1 • B1) ~[KB]~ (A2 • B2)))
         · apply Typing.appt (K := KA) (P := ((A1⟨Ren.succ Ty⟩ • B1⟨Ren.succ Ty⟩) ~[KB]~ A2⟨Ren.succ Ty⟩ • t#0) -:> ((B1⟨Ren.succ Ty⟩ ~[KA]~ t#0)))
           · apply Typing.appt (K := KA)
              (P := ∀[KA]((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#1) ~[KB]~ A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#0) -:> ((t#1 ~[KA]~ t#0)))
             · apply Typing.appt (K := KA -:> KB)
                 (P := ∀[KA]∀[KA]((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#1) ~[KB]~ t#2 • t#0) -:> ((t#1 ~[KA]~ t#0)))
               · apply Typing.appt (K := KA -:> KB)
                   (P := ∀[KA -:> KB]∀[KA]∀[KA]((t#3 • t#1) ~[KB]~ t#2 • t#0) -:> ((t#1 ~[KA]~ t#0)))
                 · apply Typing.lamt
                   · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.all;
                     apply Kinding.arrow;
                     · apply Kinding.eq <;>
                       (apply Kinding.app;
                        · apply Kinding.var; simp; rfl
                        · apply Kinding.var; simp)
                     · apply Kinding.eq; repeat (apply Kinding.var; simp)
                   · apply Typing.lamt
                     · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                       · apply Kinding.eq <;>
                         (apply Kinding.app;
                          · apply Kinding.var; simp; rfl
                          · apply Kinding.var; simp)
                       · apply Kinding.eq; repeat (apply Kinding.var; simp)
                     · apply Typing.lamt
                       · apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                         · apply Kinding.eq <;>
                             (apply Kinding.app;
                              · apply Kinding.var; simp; rfl
                              · apply Kinding.var; simp)
                         · apply Kinding.eq; repeat (apply Kinding.var; simp)
                       · apply Typing.lamt
                         · apply Kinding.all; apply Kinding.arrow;
                           · apply Kinding.eq <;>
                             (apply Kinding.app;
                              · apply Kinding.var; simp; rfl
                              · apply Kinding.var; simp)
                           · apply Kinding.eq; repeat (apply Kinding.var; simp)
                         · apply Typing.lam
                           · apply Kinding.eq <;>
                               (apply Kinding.app;
                                · apply Kinding.var; simp; rfl
                                · apply Kinding.var; simp)
                           · apply Typing.prj (n := 1) (T := ((t#3 • t#1) ~[KB]~ t#2 • t#0))
                             · apply Typing.var; simp; apply Kinding.eq <;>
                               (apply Kinding.app;
                                · apply Kinding.var; simp; rfl
                                · apply Kinding.var; simp)
                             · apply CoercionProject.snd_app
                               · apply Kinding.var; simp
                               · apply Kinding.var; simp
                 · apply jA1
                 · simp
               apply jA2
               · rw[Ty.subst_all, Ty.subst_all, Ty.subst_arr, Ty.subst_eq, Ty.subst_app, Ty.subst_eq];
                 rw[succ_succ_succ_subst_lemma]; simp
             apply jB1
             rw[Ty.subst_all, Ty.subst_arr, Ty.subst_eq, Ty.subst_app, succ_succ_subst_lemma];
             rw[Ty.subst_eq];
             rw[Ty.subst_app, Ty.subst_var]; rw[succ_succ_subst_lemma]; simp
           · apply jB2
           · simp
         · apply j
    ⟩


  -- appc : (A ~ B) -> C ~ D -> (A • C ~ B • D)
   -- (∀[★ -:> ★]∀[★ -:> ★]∀[★]∀[★] (t#3 ~[★ -:> ★]~ t#2) -:> (t#1 ~[★]~ t#0) -:> ((t#3 • t#1) ~[★]~ (t#2 • t#0)))
   --          (Λ[★ -:> ★]Λ[★ -:> ★]Λ[★]Λ[★] λ[t#3 ~[★ -:> ★]~ t#2] λ[t#1 ~[★]~ t#0]
   --                  (.cast ((t#4 • t#2) ~[★]~ (t#0 • t#1)) #1                           -- A • C ~ B • D
   --                    (.cast ((t#4 • t#2) ~[★]~ (t#4 • t#0)) #0 (refl! (t#3 • t#1))))), -- A • C ~ A • D
   --                                                                                  -- A • C ~ A • C


def Term.appc (KA KB : Kind): Term :=
  Λ[KA -:> KB]Λ[KA -:> KB]Λ[KA]Λ[KA]λ[t#3 ~[KA -:> KB]~ t#2] λ[t#1 ~[KA]~ t#0]
        (.cast ((t#4 • t#2) ~[KB]~ (t#0 • t#1)) #1                           -- A • C ~ B • D
        (.cast ((t#4 • t#2) ~[KB]~ (t#4 • t#0)) #0 (refl! (t#3 • t#1))))

def EqGraph.appc (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv) (t1 t2 : Term) (KA KB : Kind) (A1 A2 B1 B2 : Ty)
  (j1 : (G&Δ, Γ ⊢ t1 : (A1 ~[KA -:> KB]~ A2))) (j2 : (G&Δ, Γ ⊢ t2 : (B1 ~[KA]~ B2))) :
  ((t : Term) ×' (G&Δ, Γ ⊢ t : ((A1 • B1) ~[KB]~ (A2 • B2)))) :=
  ⟨(((((Term.appc KA KB •[A1]) •[A2]) •[B1]) •[B2]) • t1) • t2,
   by have lem1 := terms_have_star_types wf j1
      have lem2 := terms_have_star_types wf j2
      cases lem1; case _ jA1 jA2 =>
      cases lem2; case _ jB1 jB2 =>
      apply Typing.app (A := B1 ~[KA]~ B2)
      · apply Typing.app (A := (A1 ~[KA -:> KB]~ A2))
        · apply Typing.appt (K := KA)
                (P := (A1⟨Ren.succ Ty⟩ ~[KA -:> KB]~ A2⟨Ren.succ Ty⟩) -:> (B1⟨Ren.succ Ty⟩ ~[KA]~ t#0) -:> ((A1⟨Ren.succ Ty⟩ • B1⟨Ren.succ Ty⟩) ~[KB]~ (A2⟨Ren.succ Ty⟩ • t#0)))
          · apply Typing.appt (K := KA)
                (P := ∀[KA](A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[KA -:> KB]~ A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩) -:> (t#1 ~[KA]~ t#0) -:> ((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#1) ~[KB]~ (A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#0)))
            · apply Typing.appt (K := KA -:> KB)
                (P := ∀[KA]∀[KA](A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[KA -:> KB]~ t#2) -:> (t#1 ~[KA]~ t#0) -:> ((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ • t#1) ~[KB]~ (t#2 • t#0)))
              · apply Typing.appt (K := KA -:> KB)
                 (P := ∀[KA -:> KB]∀[KA]∀[KA](t#3 ~[KA -:> KB]~ t#2) -:> ((t#1 ~[KA]~ t#0) -:> ((t#3 • t#1) ~[KB]~ (t#2 • t#0))))
                · simp only [Term.appc];
                  apply Typing.lamt
                  · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                    · apply Kinding.eq <;> (apply Kinding.var; simp)
                    · apply Kinding.arrow
                      · apply Kinding.eq <;> (apply Kinding.var; simp)
                      · apply Kinding.eq <;> (apply Kinding.app (A := KA); repeat (apply Kinding.var; simp))
                  · apply Typing.lamt
                    · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                      · apply Kinding.eq <;> (apply Kinding.var; simp)
                      · apply Kinding.arrow
                        · apply Kinding.eq <;> (apply Kinding.var; simp)
                        · apply Kinding.eq <;> (apply Kinding.app (A := KA); repeat (apply Kinding.var; simp))
                    · apply Typing.lamt
                      · apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                        · apply Kinding.eq <;> (apply Kinding.var; simp)
                        · apply Kinding.arrow;
                          · apply Kinding.eq <;> (apply Kinding.var; simp)
                          · apply Kinding.eq <;> (apply Kinding.app (A := KA); repeat (apply Kinding.var; simp))
                      · apply Typing.lamt
                        · apply Kinding.all; apply Kinding.arrow;
                          · apply Kinding.eq <;> (apply Kinding.var; simp)
                          · apply Kinding.arrow;
                            · apply Kinding.eq <;> (apply Kinding.var; simp)
                            · apply Kinding.eq <;> (apply Kinding.app (A := KA); repeat (apply Kinding.var; simp))
                        · apply Typing.lam
                          · apply Kinding.eq <;> (apply Kinding.var; simp)
                          · apply Typing.lam
                            · apply Kinding.eq <;> (apply Kinding.var; simp)
                            · apply Typing.cast (K := KA -:> KB) (A := t#3) (B := t#2)
                              · apply Kinding.eq <;> (apply Kinding.app (A := KA); repeat (apply Kinding.var; simp))
                              · apply Typing.var
                                · simp
                                · apply Kinding.eq <;> (apply Kinding.var; simp)
                              · apply Typing.cast (K := KA) (A := t#1) (B := t#0)
                                · apply Kinding.eq <;> (apply Kinding.app (A := KA); repeat (apply Kinding.var; simp))
                                · apply Typing.var
                                  · simp
                                  · apply Kinding.eq; repeat (apply Kinding.var; simp)
                                · simp; apply Typing.refl
                                  · apply Kinding.app (A := KA); repeat (apply Kinding.var; simp)
                                · simp
                              · simp
                · apply jA1
                · simp
              · apply jA2
              · rw[Ty.subst_all, Ty.subst_all, Ty.subst_arr, Ty.subst_arr, Ty.subst_eq, Ty.subst_eq,
                   Ty.subst_eq, Ty.subst_app, Ty.subst_app, succ_succ_succ_subst_lemma]; simp
            · apply jB1
            · rw[Ty.subst_all, Ty.subst_arr, Ty.subst_arr, Ty.subst_eq, Ty.subst_eq, Ty.subst_eq, Ty.subst_app, Ty.subst_app, succ_succ_subst_lemma, succ_succ_subst_lemma]; simp
          · apply jB2
          · simp
        · apply j1
      · apply j2 ⟩

def Term.arrowc (KA KB : Kind): Term :=
  Λ[KA]Λ[KA]Λ[KB]Λ[KB]λ[t#3 ~[KA]~ t#2] λ[t#1 ~[KB]~ t#0]
        (.cast ((t#4 -:> t#2) ~[KB]~ (t#0 -:> t#1)) #1                           -- A -:> C ~ B -:> D
        (.cast ((t#4 -:> t#2) ~[KB]~ (t#4 -:> t#0)) #0 (refl! (t#3 -:> t#1))))


def EqGraph.arrowc (G : GlobalEnv) (wf : ⊢ G) (Δ : KindEnv) (Γ : TyEnv)
  (t1 t2 : Term) (A1 A2 B1 B2 : Ty)
  (j1 : (G&Δ, Γ ⊢ t1 : (A1 ~[★]~ A2))) (j2 : (G&Δ, Γ ⊢ t2 : (B1 ~[★]~ B2))) :
  ((t : Term) ×' (G&Δ, Γ ⊢ t : ((A1 -:> B1) ~[★]~ (A2 -:> B2)))) :=
  ⟨ ((((((Term.arrowc ★ ★) •[A1]) •[A2]) •[B1]) •[B2]) • t1) • t2,
   by have lem1 := terms_have_star_types wf j1
      have lem2 := terms_have_star_types wf j2
      cases lem1; case _ jA1 jA2 =>
      cases lem2; case _ jB1 jB2 =>
      apply Typing.app (A := B1 ~[★]~ B2)
      · apply Typing.app (A := (A1 ~[★]~ A2))
        · apply Typing.appt (K := ★)
                (P := (A1⟨Ren.succ Ty⟩ ~[★]~ A2⟨Ren.succ Ty⟩) -:> (B1⟨Ren.succ Ty⟩ ~[★]~ t#0) -:> ((A1⟨Ren.succ Ty⟩ -:> B1⟨Ren.succ Ty⟩) ~[★]~ (A2⟨Ren.succ Ty⟩ -:> t#0)))
          · apply Typing.appt (K := ★)
                (P := ∀[★](A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[★]~ A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩) -:> (t#1 ~[★]~ t#0) -:> ((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ -:> t#1) ~[★]~ (A2⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ -:>  t#0)))
            · apply Typing.appt (K := ★)
                (P := ∀[★]∀[★](A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ ~[★]~ t#2) -:> (t#1 ~[★]~ t#0) -:> ((A1⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩⟨Ren.succ Ty⟩ -:>  t#1) ~[★]~ (t#2 -:>  t#0)))
              · apply Typing.appt (K := ★)
                 (P := ∀[★]∀[★]∀[★](t#3 ~[★]~ t#2) -:> ((t#1 ~[★]~ t#0) -:> ((t#3 -:> t#1) ~[★]~ (t#2 -:> t#0))))
                · simp only [Term.arrowc];
                  apply Typing.lamt
                  · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                    · apply Kinding.eq <;> (apply Kinding.var; simp)
                    · apply Kinding.arrow
                      · apply Kinding.eq <;> (apply Kinding.var; simp)
                      · apply Kinding.eq <;> (apply Kinding.arrow ; repeat (apply Kinding.var; simp))
                  · apply Typing.lamt
                    · apply Kinding.all; apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                      · apply Kinding.eq <;> (apply Kinding.var; simp)
                      · apply Kinding.arrow
                        · apply Kinding.eq <;> (apply Kinding.var; simp)
                        · apply Kinding.eq <;> (apply Kinding.arrow; repeat (apply Kinding.var; simp))
                    · apply Typing.lamt
                      · apply Kinding.all; apply Kinding.all; apply Kinding.arrow;
                        · apply Kinding.eq <;> (apply Kinding.var; simp)
                        · apply Kinding.arrow;
                          · apply Kinding.eq <;> (apply Kinding.var; simp)
                          · apply Kinding.eq <;> (apply Kinding.arrow; repeat (apply Kinding.var; simp))
                      · apply Typing.lamt
                        · apply Kinding.all; apply Kinding.arrow;
                          · apply Kinding.eq <;> (apply Kinding.var; simp)
                          · apply Kinding.arrow;
                            · apply Kinding.eq <;> (apply Kinding.var; simp)
                            · apply Kinding.eq <;> (apply Kinding.arrow; repeat (apply Kinding.var; simp))
                        · apply Typing.lam
                          · apply Kinding.eq <;> (apply Kinding.var; simp)
                          · apply Typing.lam
                            · apply Kinding.eq <;> (apply Kinding.var; simp)
                            · apply Typing.cast (K := ★) (A := t#3) (B := t#2)
                              · apply Kinding.eq <;> (apply Kinding.arrow; repeat (apply Kinding.var; simp))
                              · apply Typing.var
                                · simp
                                · apply Kinding.eq <;> (apply Kinding.var; simp)
                              · apply Typing.cast (K := ★) (A := t#1) (B := t#0)
                                · apply Kinding.eq <;> (apply Kinding.arrow; repeat (apply Kinding.var; simp))
                                · apply Typing.var
                                  · simp
                                  · apply Kinding.eq; repeat (apply Kinding.var; simp)
                                · simp; apply Typing.refl
                                  · apply Kinding.arrow; repeat (apply Kinding.var; simp)
                                · simp
                              · simp
                · apply jA1
                · simp
              · apply jA2
              · rw[Ty.subst_all, Ty.subst_all, Ty.subst_arr, Ty.subst_arr, Ty.subst_eq, Ty.subst_eq,
                   Ty.subst_eq, Ty.subst_arr, Ty.subst_arr, succ_succ_succ_subst_lemma]; simp
            · apply jB1
            · rw[Ty.subst_all, Ty.subst_arr, Ty.subst_arr, Ty.subst_eq, Ty.subst_eq, Ty.subst_eq, Ty.subst_arr, Ty.subst_arr, succ_succ_subst_lemma, succ_succ_subst_lemma]; simp
          · apply jB2
          · simp
        · apply j1
      · apply j2 ⟩



end Core.Ppcc
