module

public import ANNS.ChapterI.GreeneMetricEnergy
public import ANNS.ChapterI.EllipticSectionCutoff

/-! # Compactly supported scalar tests on open subsets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}


variable (n) in
structure Test (U : Set M) (f : M → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ U

theorem Test.mono (h : Test n K f) (hs : K ⊆ U) : Test n U f :=
  ⟨h.smooth,h.compact,h.support.trans hs⟩

theorem Test.mul_left (h : Test n U f) (hg : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ g) :
    Test n U (g*f) := ⟨hg.mul h.smooth,h.compact.mul_left,
      tsupport_mul_subset_right.trans h.support⟩

theorem Test.mul_right (h : Test n U f) (hg : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ g) :
    Test n U (f*g) := ⟨h.smooth.mul hg,h.compact.mul_right,
      tsupport_mul_subset_left.trans h.support⟩

theorem Test.add (hf : Test n U f) (hg : Test n U g) :
    Test n U (f+g) :=
  ⟨hf.smooth.add hg.smooth,hf.compact.add hg.compact,
    (tsupport_add _ _).trans (union_subset hf.support hg.support)⟩

theorem Test.smul (hf : Test n U f) (r : ℝ) : Test n U (r • f) :=
  hf.mul_left (contMDiff_const (c := r))

theorem smooth_of_support (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U)
    (hs : tsupport f ⊆ U) : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f := by
  intro p
  by_cases hp : p ∈ U
  · exact hf.contMDiffAt (ho.mem_nhds hp)
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun ht ↦ hp (hs ht)))

theorem Test.mul_on (h : Test n U f) (ho : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ g U) :
    Test n U (f*g) := by
  have hs : tsupport (f*g) ⊆ U := tsupport_mul_subset_left.trans h.support
  exact ⟨smooth_of_support ho (h.smooth.contMDiffOn.mul hg) hs,h.compact.mul_right,hs⟩

variable [IsManifold 𝓘(ℝ,Chart n) ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (n) in
theorem cutoff (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ a : M → ℝ,Test n U a ∧ (∀ p ∈ K,a =ᶠ[𝓝 p] (fun _ ↦ 1)) ∧ ∀ p,a p ∈ Icc 0 1 := by
  obtain ⟨a,ha,hc,ht,h1,hb⟩ := compact_cutoff (n := n) hk ho hs
  exact ⟨a,⟨ha,hc,ht⟩,fun _ hp ↦ mem_interior_iff_mem_nhds.mp (h1 hp),hb⟩

theorem extend (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) :
    ∃ g,Test n U g ∧ ∀ p ∈ K,g =ᶠ[𝓝 p] f := by
  obtain ⟨a,ha,h1,_⟩ := cutoff n hk ho hs
  refine ⟨_,ha.mul_on ho hf,fun p hp ↦ ?_⟩
  filter_upwards [h1 p hp] with q hq
  simp [hq]


end Beltrami

end ANNS.GreeneWu
