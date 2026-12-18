module

public import Oka.CohomologyDoubleNumbers

/-! Cancellation of incoming and outgoing boundaries for an arbitrary complex shape and alternating weights. -/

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

def Alternates (c : ComplexShape ι) (w : ι → ℤ) : Prop :=
  ∀ i j, c.Rel i j → w i + w j = 0

theorem zero_rank {P Q : ModuleCat.{0} ℂ} {v : P ⟶ Q} (h : v = 0) : dimImage v = 0 := by
  subst v
  change Module.finrank ℂ (LinearMap.range (0 : P →ₗ[ℂ] Q)) = 0
  rw [LinearMap.range_zero,finrank_bot]

theorem off_rank (i j : ι) (h : ¬ c.Rel i j) : dimImage (K.d i j) = 0 :=
  zero_rank (K.shape i j h)

variable (m : ∀ r, FiniteDimensional ℂ ↥(K.X r))
    (z : ∀ r ∉ F, Module.finrank ℂ ↥(K.X r) = 0)
include m z

theorem outside (i : ι) (h : i ∉ F) : IsZero (K.X i) :=
  let _ := m i
  ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp (z i h))

theorem incoming (w : ι → ℤ) (j : ι) :
    ∑ i ∈ F, w j * (dimImage (K.d i j) : ℤ) = w j * (dimImage (K.d (c.prev j) j) : ℤ) := by
  refine Finset.sum_eq_single _ ?_ ?_
  · intro i _ h
    rw [off_rank i j (fun e => h (c.prev_eq' e).symm),Nat.cast_zero,mul_zero]
  · intro h
    rw [zero_rank ((outside m z _ h).eq_of_src (K.d _ j) _),Nat.cast_zero,mul_zero]

theorem outgoing (w : ι → ℤ) (i : ι) :
    ∑ j ∈ F, w i * (dimImage (K.d i j) : ℤ) = w i * (dimImage (K.d i (c.next i)) : ℤ) := by
  refine Finset.sum_eq_single _ ?_ ?_
  · intro j _ h
    rw [off_rank i j (fun e => h (c.next_eq' e).symm),Nat.cast_zero,mul_zero]
  · intro h
    rw [zero_rank ((outside m z _ h).eq_of_tgt (K.d i _) _),Nat.cast_zero,mul_zero]

theorem cancel (h : Alternates c w) :
    (∑ j ∈ F, w j * (dimImage (K.d (c.prev j) j) : ℤ)) +
      (∑ i ∈ F, w i * (dimImage (K.d i (c.next i)) : ℤ)) = 0 := by
  simp_rw [← incoming m z,← outgoing m z]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e : c.Rel i j
  · rw [← add_mul,add_comm,h i j e,zero_mul]
  · rw [off_rank i j e,Nat.cast_zero,mul_zero,mul_zero,add_zero]
end Oka.Grauert.AnalyticSpace.Cohomology.Double
