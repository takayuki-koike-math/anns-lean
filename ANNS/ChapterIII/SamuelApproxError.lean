module

public import ANNS.ChapterIII.SamuelShiftTaylor

/-! # ANNS III.2.71–72. Submodules of arrays of prescribed total weight -/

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

/-- Arrays vanishing up to a given total weight in the base and the variables. -/
def errorSpace (J : Ideal B) (k : ℕ) : Submodule B (Multiset ι → B) where
  carrier := {g | Weight J k g}
  zero_mem' := fun _ => Ideal.zero_mem _
  add_mem' a b := Weight.add a b
  smul_mem' b _ a := fun i => Ideal.mul_mem_left _ b (a i)

theorem error_iff : g ∈ errorSpace J k ↔ Weight J k g := Iff.rfl

theorem error_mono (J : Ideal B) (h : k ≤ n) :
    errorSpace (ι := ι) J n ≤ errorSpace J k :=
  fun _ e => Weight.mono e h

theorem push_error (h : g ∈ errorSpace J k) (t : Multiset ι) :
    push t g ∈ errorSpace J k :=
  (Weight.shift_by h t).mono (Nat.le_add_right _ _)

theorem smul_error (J : Ideal B) (n k : ℕ) :
    J^n • errorSpace (ι := ι) J k ≤ errorSpace J (n+k) :=
  Submodule.smul_le.mpr fun _ a _ b => Weight.scale b a

theorem pow_error (J : Ideal B) (k : ℕ) (M : Submodule B (Multiset ι → B)) :
    J^k • M ≤ errorSpace J k := by
  rw [← Nat.add_zero k]
  exact (Submodule.smul_mono le_rfl (show M ≤ errorSpace J 0 from
    fun g _ => Weight.of_low fun s h => by omega)).trans (smul_error J k 0)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
