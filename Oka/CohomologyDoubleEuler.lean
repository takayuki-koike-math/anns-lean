module

public import Oka.CohomologyDoubleSigns

/-! Euler–Poincaré for a complex of finite-dimensional vector spaces supported on any given finite set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open HomologicalComplex Row.Block
open scoped ENat
variable {ι : Type} {c : ComplexShape ι} {w : ι → ℤ}
variable {K : HomologicalComplex (ModuleCat.{0} ℂ) c} {F : Finset ι}

theorem linear_euler (m : ∀ r, FiniteDimensional ℂ ↥(K.X r))
    (z : ∀ r ∉ F, Module.finrank ℂ ↥(K.X r) = 0) (h : Alternates c w) :
    (∑ i ∈ F, w i * (Module.finrank ℂ ↥(K.homology i) : ℤ)) =
      ∑ i ∈ F, w i * (Module.finrank ℂ ↥(K.X i) : ℤ) := by
  have e (i : ι) :
      Module.finrank ℂ ↥(K.homology i) +
        (dimImage (K.d (c.prev i) i) + dimImage (K.d i (c.next i))) =
      Module.finrank ℂ ↥(K.X i) := by
    let _ : FiniteDimensional ℂ ↥(K.sc i).X₂ := m i
    rw [← add_assoc]
    exact balance_linear (K.sc i)
  calc
    _ = (∑ i ∈ F, w i * (Module.finrank ℂ ↥(K.homology i) : ℤ)) +
        ((∑ i ∈ F, w i * (dimImage (K.d (c.prev i) i) : ℤ)) +
          (∑ i ∈ F, w i * (dimImage (K.d i (c.next i)) : ℤ))) := by rw [cancel m z h,add_zero]
    _ = _ := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e i,Nat.cast_add,Nat.cast_add,mul_add,mul_add]

theorem up : Alternates (ComplexShape.up ℕ) (fun n => (-1 : ℤ) ^ n) := by
  intro i j h
  change i + 1 = j at h
  change (-1 : ℤ) ^ i + (-1 : ℤ) ^ j = 0
  rw [← h,pow_succ,mul_neg_one,add_neg_cancel]

theorem down : Alternates (ComplexShape.down ℕ) (fun n => (-1 : ℤ) ^ n) := by
  intro i j h
  change j + 1 = i at h
  change (-1 : ℤ) ^ i + (-1 : ℤ) ^ j = 0
  rw [← h,pow_succ,mul_neg_one,neg_add_cancel]

def sign (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem int_up : Alternates (ComplexShape.up ℤ) sign := by
  intro i j h
  change i + 1 = j at h
  unfold sign
  split_ifs <;> omega

theorem int_down : Alternates (ComplexShape.down ℤ) sign := by
  intro i j h
  exact (add_comm _ _).trans (int_up j i h)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
