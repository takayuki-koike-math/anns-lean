module

public import ANNS.ChapterIII.SamuelSuccessiveGain

/-! # ANNS III.2.71–72. The logarithmic operators and multiplication by one variable -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable {F : Submodule A (Multiset ι → A)}
variable {T : Transport β ι}

theorem push_next (i j : ι) (g : Multiset ι → B) (s : Multiset ι) :
    pushVar j g (i ::ₘ s) = pushVar j (fun u => g (i ::ₘ u)) s +
      (if i = j then g s else 0) := by
  by_cases e : i = j
  · subst j
    rw [push_cons,ite_eq_left rfl,succ_nsmul]
    by_cases h : i ∈ s
    · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem h
      rw [push_cons,Multiset.count_cons_self]
    rw [push_miss h,Multiset.count_eq_zero_of_notMem h,zero_smul]
  rw [ite_eq_right e,add_zero,push_other (Ne.symm e)]
  rfl

namespace Transport

theorem act_pushVar (T : Transport β ι) (i j : ι) (g : Multiset ι → B) :
    T.act i (pushVar j g) = pushVar j (T.act i g) + T.rate i • pushVar j g +
      (if i = j then g else 0) := by
  funext s
  have a : (if i = j then g else (0 : Multiset ι → B)) s =
      if i = j then g s else 0 := by split <;> rfl
  rw [act,push_next,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a]
  by_cases h : j ∈ s
  · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem h
    have r (k : ℕ) (x : B) : T.dir i (k • x) = k • T.dir i x := map_nsmul (T.dir i).op _ _
    rw [push_cons,push_cons,push_cons,r,act,Multiset.card_cons]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [push_miss h,push_miss h,push_miss h,FieldDer.zero]
  ring

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
