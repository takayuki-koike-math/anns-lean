module

public import ANNS.ChapterIII.LeafVelocity
public import ANNS.ChapterIII.HartogsWeak
public import ANNS.ChapterIII.AtlasFunctions

/-! # ANNS III.2.10(ii). Apply III.1.18(iii) to a J-linear real differential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

open WeakWirtinger CauchyRiemann

variable {Φ : H m → H n} {W : Set (H m)}

/-- Express the real Jacobian condition in the Euclidean coordinates of III.1.18. -/
theorem coordinate_CR (hs : ∀ z ∈ W, ContDiffAt ℝ ∞ Φ z)
    (hc : ∀ z ∈ W, ∀ v, fderiv ℝ Φ z (I • v) = I • fderiv ℝ Φ z v) (i : Fin n) :
    SmoothSolution (CauchyRiemann.coords m ⁻¹' W) ((fun z ↦ Φ z i) ∘ CauchyRiemann.coords m) := by
  let p : H n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let e := CauchyRiemann.coords m
  constructor
  · intro x hx
    exact (((p.restrictScalars ℝ).contDiff.contDiffAt.comp (e x) (hs _ hx)).comp x
      (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt).contDiffWithinAt
  · intro j x hx
    have hd := (p.restrictScalars ℝ).hasFDerivAt.comp x
      (((hs (e x) hx).differentiableAt (by simp)).hasFDerivAt.comp x
        (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt)
    have hi : e (imagDirection j) = I • e (realDirection j) := by
      rw [← map_smul,smul_realDirection]; rfl
    let L := fderiv ℝ Φ (e x)
    change (1/2:ℂ) * (fderiv ℝ (p ∘ Φ ∘ e) x (realDirection j) +
      I * fderiv ℝ (p ∘ Φ ∘ e) x (imagDirection j)) = 0
    rw [show fderiv ℝ (p ∘ Φ ∘ e) x = _ from hd.fderiv]
    change (1/2:ℂ) * (p (L (e (realDirection j))) + I * p (L (e (imagDirection j)))) = 0
    rw [hi,show L (I • e (realDirection j)) = I • L (e (realDirection j)) from hc _ hx _,
      map_smul,smul_eq_mul,← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel,mul_zero]

theorem analytic_of_J (ho : IsOpen W) (hs : ∀ z ∈ W, ContDiffAt ℝ ∞ Φ z)
    (hc : ∀ z ∈ W, ∀ v, fderiv ℝ Φ z (I • v) = I • fderiv ℝ Φ z v) :
    AnalyticOnNhd ℂ Φ W := by
  intro z hz
  apply (analyticAt_pi_iff (f := fun i z ↦ Φ z i)).mpr
  intro i
  have ht := (theorem_1_18_i_iii (f := fun z ↦ Φ z i) ho).mpr (coordinate_CR hs hc i)
  exact (Hartogs.separate_iff_analytic ho).mp ht z hz

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
