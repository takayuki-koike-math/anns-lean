module

public import ANNS.ChapterI.ChartTangentMaps
public import Mathlib.Geometry.Manifold.BumpFunction

/-! # Global smooth functions realizing prescribed local germs

Finite dimensionality and the Hausdorff condition supply a smooth bump
supported inside the given open set. In particular, extending a local
phase for I.8.26 requires no accepted extension theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace ANNS.ManifoldSmoothGerms

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_global {U : Set M} (hU : IsOpen U) {f : M → F}
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) {x : M} (hx : x ∈ U) :
    ∃ g : M → F,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) x).mem_iff.mp
    (hU.mem_nhds hx)
  refine ⟨fun y ↦ b y • f y,?_,?_,?_⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hyU := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul ((hf y hyU).contMDiffAt (hU.mem_nhds hyU))
  · exact b.hasCompactSupport.smul_right
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [hy,Pi.one_apply,one_smul]

end ANNS.ManifoldSmoothGerms
