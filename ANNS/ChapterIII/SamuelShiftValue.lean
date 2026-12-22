module

public import ANNS.ChapterIII.SamuelShiftMonomial

/-! # ANNS III.2.71–72. Shift factors and separation of coefficients of a fixed degree -/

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

theorem push_hit (β : ℂ →+* B) (s t : Multiset ι) :
    ∃ c : B, IsUnit c ∧ ∀ g : Multiset ι → B, push t g (s+t) = c * g s := by
  induction t using Multiset.induction_on with
  | empty =>
    exact ⟨1,isUnit_one,fun _ => by rw [add_zero,push_zero,one_mul]⟩
  | cons i t ih =>
    obtain ⟨c,h,e⟩ := ih
    refine ⟨(((s+t).count i + 1 : ℕ) : B)*c,(cast_unit β _).mul h,fun g => ?_⟩
    rw [Multiset.add_cons,push_step,push_cons,e,nsmul_eq_mul,mul_assoc]

theorem push_vanish (h : ¬ t ≤ s) (g : Multiset ι → B) : push t g s = 0 := by
  induction t using Multiset.induction_on generalizing s with
  | empty => exact (h (Multiset.zero_le _)).elim
  | cons i t ih =>
    rw [push_step]
    by_cases v : i ∈ s
    · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem v
      rw [push_cons,ih (fun e => h (Multiset.cons_le_cons _ e)),smul_zero]
    exact push_miss v _

theorem push_isolate (h : s.card ≤ t.card) (e : s ≠ t) (g : Multiset ι → B) :
    push t g s = 0 := by
  apply push_vanish
  intro v
  obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp v
  rw [Multiset.card_add] at h
  rw [Multiset.card_eq_zero.mp (by omega : u.card = 0),add_zero] at e
  exact e rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
