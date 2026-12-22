module

public import ANNS.ChapterIII.PerezLinearization
public import ANNS.ChapterIII.PerezRadialMeasure
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # ANNS after III.3.30. Two-sided boundary orbits approaching the origin -/

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- A nontrivial compact set has a boundary point other than the origin. -/
theorem nonzero_frontier (hc : IsCompact K) (hn : K.Nontrivial) (h0 : (0 : ℂ) ∈ K) :
    ∃ x ∈ frontier K, x ≠ 0 := by
  obtain ⟨a,ha,hna⟩ := hn.exists_ne 0
  obtain ⟨b,hb⟩ := nonempty_compl.mpr hc.ne_univ
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hp := (isConnected_compl_singleton_of_one_lt_rank hr (0 : ℂ)).isPreconnected
  by_contra h
  have hs : ({0} : Set ℂ)ᶜ ⊆ Kᶜ := by
    apply hp.subset_of_closure_inter_subset hc.isClosed.isOpen_compl
      ⟨b,show b ≠ 0 from fun he => hb (he.symm ▸ h0),hb⟩
    rintro x ⟨hx,hx'⟩
    by_contra hxK
    apply h
    refine ⟨x,?_,hx'⟩
    rw [← frontier_compl,hc.isClosed.isOpen_compl.frontier_eq]
    exact ⟨hx,hxK⟩
  exact (hs hna) ha

namespace SiegelCompactum

/-- The actual action of the given branches on the frontier. -/
def boundary (hk : SiegelCompactum f K) : frontier K ≃ₜ frontier K :=
  boundaryMap f hk.compact.isClosed hk.branches.source hk.invariant

theorem approach_zero (hk : SiegelCompactum f K) (hm : ‖deriv f 0‖ = 1)
    (hl : ¬ LinearizableAtZero f) (hd : Dense (denseOrbits hk.boundary)) :
    ∃ x ∈ denseOrbits hk.boundary, x.val ≠ 0 ∧ ∃ u : ℕ → ℤ,
      Tendsto (fun i => (u i).natAbs) atTop atTop ∧
      Tendsto (fun i => ((hk.boundary ^ u i) x).val) atTop (𝓝 0) := by
  let z : frontier K := ⟨0,non_linearizable_frontier hk hm hl⟩
  have hz : hk.boundary z = z := Subtype.ext hk.branches.fixed
  obtain ⟨y,hy,hy0⟩ := nonzero_frontier hk.compact hk.nontrivial hk.zero
  let : Nontrivial (frontier K) := ⟨⟨⟨y,hy⟩,z,fun e => hy0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨x,hx,hn,u,hu,ht⟩ := exists_approach hk.boundary hz hd
  exact ⟨x,hx,fun e => hn (Subtype.ext e),u,hu,continuous_subtypeVal.continuousAt.tendsto.comp ht⟩

end SiegelCompactum
end ANNS.ChapterIII.Dynamics.Perez