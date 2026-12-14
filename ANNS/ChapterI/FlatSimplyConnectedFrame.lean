module

public import ANNS.ChapterI.FlatSimplyConnectedTrivialization
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # I.8.44: the constructed flat sections form a global frame

For a linear structure-group action, extending any basis by the constructed
flat sections gives a basis in every fiber chart. The coordinates are locally
constant and, on a smooth base, are smooth in the original fiber topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι X G F J : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [IsTopologicalGroup G]
  [TopologicalSpace F] [AddCommGroup F] [Module ℂ F]
  [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
  (c : Cocycle ι X G) (hc : c.IsFlat) (b : Module.Basis J ℂ F)

def flatFrameCoordinates (i : ι) (x : c.U i) : Module.Basis J ℂ F :=
  b.map (DistribMulAction.toLinearEquiv ℂ F ((c.flatGauge hc i x)⁻¹))

theorem flatFrameCoordinates_apply (i : ι) (x : c.U i) (j : J) :
    c.flatFrameCoordinates hc b i x j=(c.localTrivialization i (c.flatSection hc (b j) x)).2 := by
  rw [c.flatSection_chart hc (b j) i]
  rfl

theorem flatFrame_linearIndependent (i : ι) (x : c.U i) :
    LinearIndependent ℂ (fun j ↦ (c.localTrivialization i (c.flatSection hc (b j) x)).2) := by
  have he : (fun j ↦ (c.localTrivialization i (c.flatSection hc (b j) x)).2)=
      c.flatFrameCoordinates hc b i x := funext (fun j ↦ (c.flatFrameCoordinates_apply hc b i x j).symm)
  rw [he]
  exact (c.flatFrameCoordinates hc b i x).linearIndependent

theorem flatFrame_span (i : ι) (x : c.U i) :
    Submodule.span ℂ (range (fun j ↦ (c.localTrivialization i (c.flatSection hc (b j) x)).2))=⊤ := by
  have he : (fun j ↦ (c.localTrivialization i (c.flatSection hc (b j) x)).2)=
      c.flatFrameCoordinates hc b i x := funext (fun j ↦ (c.flatFrameCoordinates_apply hc b i x j).symm)
  rw [he]
  exact (c.flatFrameCoordinates hc b i x).span_eq

end ANNS.CousinData.Cocycle

namespace ANNS.FlatFrameSmoothness

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem locallyConstant_contMDiff {f : M → F} (hf : IsLocallyConstant f) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  intro x
  exact contMDiffAt_const.congr_of_eventuallyEq (hf.eventually_eq x)

end ANNS.FlatFrameSmoothness

namespace ANNS.CousinData.Cocycle

variable {ι E X G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MulAction G F] [ContinuousSMul G F]

theorem flatSection_coordinates_contMDiff (c : Cocycle ι X G) (hc : c.IsFlat) (v : F) (i : ι) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
      (fun x : (⟨c.U i,c.isOpen_U i⟩ : TopologicalSpace.Opens X) ↦
        (c.localTrivialization i (c.flatSection hc v x)).2) :=
  ANNS.FlatFrameSmoothness.locallyConstant_contMDiff
    (c.flatSection_coordinates_locallyConstant hc v i)

end ANNS.CousinData.Cocycle
