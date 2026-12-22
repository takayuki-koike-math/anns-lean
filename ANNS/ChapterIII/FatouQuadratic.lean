module

public import ANNS.ChapterIII.SubsequenceFibreLimit

/-! # ANNS III.2.107. Fatou's lemma for a sequence of nonnegative real energies under a convergent upper bound -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


open scoped ENNReal

theorem fatou_limit {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ} {D : ℕ → ℝ} {C : ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hn : ∀ i x, 0 ≤ F i x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hb : ∀ i, (∫ x,F i x ∂μ) ≤ D i) (hd : Tendsto D atTop (𝓝 C)) :
    Integrable f μ ∧ (∫ x,f x ∂μ) ≤ C := by
  have hzero : 0 ≤ᵐ[μ] f := ht.mono fun x hx ↦
    ge_of_tendsto hx (Eventually.of_forall (fun i ↦ hn i x))
  have hc : 0 ≤ C := ge_of_tendsto hd (Eventually.of_forall fun i ↦
    (integral_nonneg (μ := μ) (hn i)).trans (hb i))
  have h : (∫⁻ x,ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x,liminf (fun i ↦ ENNReal.ofReal (F i x)) atTop ∂μ :=
        lintegral_congr_ae (ht.mono fun _ hx ↦ (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ liminf (fun i ↦ ∫⁻ x,ENNReal.ofReal (F i x) ∂μ) atTop :=
        lintegral_liminf_le' fun i ↦ (hi i).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun i ↦ ENNReal.ofReal (D i)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hn i))]
        exact ENNReal.ofReal_le_ofReal (hb i)
      _ = _ := (ENNReal.tendsto_ofReal hd).liminf_eq
  have hfi : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i ↦ (hi i).aestronglyMeasurable) ht,
      (hasFiniteIntegral_iff_ofReal hzero).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi,(ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hfi hzero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
