module

public import ANNS.ChapterIII.PerezAverages
public import ANNS.ChapterIII.PerezCompactum
public import ANNS.ChapterIII.PerezIrrationalRim
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # ANNS III.3.26. Position of the fixed point in any Siegel compactum -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- Normalized local linearizability, in the direction sending the germ to
its multiplier. The nonzero derivative makes h a holomorphic local coordinate. -/
def LinearizableAtZero (f : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧
    ∀ᶠ z in 𝓝 0, h (f z) = deriv f 0 * h z

variable {f : OpenPartialHomeomorph ℂ ℂ} {K : Set ℂ} {θ : ℝ}

/-- The inverse of the linearizing coordinate conjugates rotations to the
original map. Membership in the compactum is equivalent before and after
the rotation because the same inverse branch is used throughout. -/
theorem interior_of_linearizable (hk : SiegelCompactum f K) (hi : Irrational θ)
    (hm : deriv f 0 = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))
    (hl : LinearizableAtZero f) : (0 : ℂ) ∈ interior K := by
  obtain ⟨h,ha,hz,hd,heq⟩ := hl
  have hs := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv (hd.trans_ne one_ne_zero)
  let e := hs.toOpenPartialHomeomorph h
  have he : (0 : ℂ) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have he0 : e 0 = 0 := hz
  have ht : (0 : ℂ) ∈ e.symm.source := he0 ▸ e.map_source he
  have ht0 : e.symm 0 = 0 := by simpa only [he0] using e.left_inv he
  have hc : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [ht0] using (e.symm.continuousAt ht).tendsto
  have hf0 := hk.branches.source hk.zero
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa only [hk.branches.fixed] using (f.continuousAt hf0).tendsto
  apply interior_of_invariant_rotation ht ht0 hk.compact hk.connected.isPreconnected
    hk.full.isPreconnected hk.zero hk.nontrivial hi hm
  filter_upwards [e.symm.open_source.mem_nhds ht, hc (f.open_source.mem_nhds hf0),
    hc (hf (e.open_source.mem_nhds he)), hc.eventually heq] with z hz' hs' hs'' h'
  change e (f (e.symm z)) = deriv f 0 * e (e.symm z) at h'
  rw [e.right_inv hz'] at h'
  rw [← h', e.left_inv hs'']
  exact (hk.mem_image_iff hs').symm

/-- ANNS Proposition III.3.26. The criterion applies to *every* Siegel
compactum, irrespective of how it was produced. -/
theorem proposition_3_26 (hk : SiegelCompactum f K) (hi : Irrational θ)
    (hm : deriv f 0 = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)) :
    LinearizableAtZero f ↔ (0 : ℂ) ∈ interior K := by
  refine ⟨interior_of_linearizable hk hi hm, fun h => ?_⟩
  have hn : ‖deriv f 0‖ = 1 := hm.symm ▸ Complex.norm_exp_ofReal_mul_I _
  exact schroeder_of_interior hk.branches.regular hk.branches.fixed rfl hn
    hk.compact.isBounded (image_subset_iff.mp hk.invariant.subset) h

/-- In the non-linearizable case the fixed point belongs to the boundary.
The average argument needs no irrationality for this implication. -/
theorem non_linearizable_frontier (hk : SiegelCompactum f K)
    (hm : ‖deriv f 0‖ = 1) (hl : ¬ LinearizableAtZero f) :
    (0 : ℂ) ∈ frontier K := by
  refine ⟨subset_closure hk.zero, fun h => hl ?_⟩
  exact schroeder_of_interior hk.branches.regular hk.branches.fixed rfl hm
    hk.compact.isBounded (image_subset_iff.mp hk.invariant.subset) h

end ANNS.ChapterIII.Dynamics.Perez
