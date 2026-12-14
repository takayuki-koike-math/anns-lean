module

public import ANNS.ChapterI.TopologicalVectorSpaces
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # ANNS Mini-Exercise I.6.3: Cauchy filter bases and metric completeness

The definitions below are the filter-base definitions on p. 41, including the
exclusion of the empty set. The proof identifies their generated filters with
mathlib's Cauchy filters. This is the same neighborhood/distance comparison used
in the Appendix, pp. 819–820; no choice of a new topology or metric is hidden.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace ANNS.TVS

variable {V : Type*}

/-- ANNS requires every member of a filter base to be nonempty. -/
def ProperBasis (B : FilterBasis V) : Prop := ∀ A ∈ B, (A : Set V).Nonempty

/-- Convergence in the filter-base formulation of ANNS. -/
def BasisConverges [TopologicalSpace V] (B : FilterBasis V) (x : V) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ A ∈ B, A ⊆ U

theorem basisConverges_iff [TopologicalSpace V] (B : FilterBasis V) (x : V) :
    BasisConverges B x ↔ B.filter ≤ 𝓝 x := Iff.rfl

theorem properBasis_iff (B : FilterBasis V) : ProperBasis B ↔ B.filter.NeBot := by
  exact B.hasBasis.neBot_iff.symm

/-- ANNS's Cauchy condition: some base member has all differences in any open
zero neighborhood. -/
def CauchyBasis [AddCommGroup V] [TopologicalSpace V] (B : FilterBasis V) : Prop :=
  ProperBasis B ∧ ∀ U : Set V, IsOpen U → 0 ∈ U → ∃ A ∈ B, A - A ⊆ U

/-- Completeness as defined in ANNS before Mini-Exercise I.6.3. -/
def BasisComplete (V : Type*) [AddCommGroup V] [TopologicalSpace V] : Prop :=
  ∀ B : FilterBasis V, CauchyBasis B → ∃ x, BasisConverges B x

section Metric

variable [AddCommGroup V] [MetricSpace V]
variable (htrans : ∀ x y a : V, dist (x + a) (y + a) = dist x y)
include htrans

/-- The identity used in the Appendix's comparison of Cauchy conditions. -/
theorem dist_sub_zero (x y : V) : dist (x - y) 0 = dist x y := by
  simpa using (htrans (x - y) 0 y).symm

/-- A Cauchy filter base in ANNS generates precisely a metric Cauchy filter. -/
theorem cauchyBasis_iff (B : FilterBasis V) : CauchyBasis B ↔ Cauchy B.filter := by
  rw [Metric.cauchy_iff]
  constructor
  · rintro ⟨hproper, hsmall⟩
    refine ⟨(properBasis_iff B).mp hproper, fun ε hε ↦ ?_⟩
    obtain ⟨A, hA, hsub⟩ := hsmall (Metric.ball 0 ε) Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    refine ⟨A, B.mem_filter_of_mem hA, fun x hx y hy ↦ ?_⟩
    have h := hsub (Set.sub_mem_sub hx hy)
    simpa only [Metric.mem_ball, dist_sub_zero htrans] using h
  · rintro ⟨hne, hsmall⟩
    refine ⟨(properBasis_iff B).mpr hne, fun U hU hzero ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
    obtain ⟨A, hA, hdist⟩ := hsmall ε hε
    obtain ⟨D, hD, hDA⟩ := B.mem_filter_iff.mp hA
    refine ⟨D, hD, ?_⟩
    rintro z ⟨x, hx, y, hy, rfl⟩
    apply hball
    simpa only [Metric.mem_ball, dist_sub_zero htrans] using hdist x (hDA hx) y (hDA hy)

/-- I.6.3 for any compatible translation-invariant metric. Neither scalar
multiplication nor an extra uniform-space assumption is needed for this comparison. -/
theorem basisComplete_iff : BasisComplete V ↔ CompleteSpace V := by
  constructor
  · intro h
    refine ⟨fun {f} hf ↦ ?_⟩
    have hb : CauchyBasis f.asBasis := (cauchyBasis_iff htrans f.asBasis).mpr (by
      simpa only [Filter.asBasis_filter] using hf)
    obtain ⟨x, hx⟩ := h f.asBasis hb
    exact ⟨x, by simpa only [Filter.asBasis_filter] using (basisConverges_iff _ _).mp hx⟩
  · intro h B hB
    let := h
    obtain ⟨x, hx⟩ := CompleteSpace.complete ((cauchyBasis_iff htrans B).mp hB)
    exact ⟨x, (basisConverges_iff _ _).mpr hx⟩

end Metric

end ANNS.TVS

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.6.3. The metric supplies the given topology; translation
invariance is stated explicitly. Specialize to any complex TVS carrying that metric. -/
theorem mini_6_3 {V : Type*} [AddCommGroup V] [MetricSpace V]
    (htrans : ∀ x y a : V, dist (x + a) (y + a) = dist x y) :
    TVS.BasisComplete V ↔ CompleteSpace V := TVS.basisComplete_iff htrans

end ANNS.ChapterI
