module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # ANNS I.3: topology and the contraction principle -/

@[expose] public section

open Filter Function Set Topology

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.3.1, following the Appendix compact-image proof. -/
theorem mini_exercise_3_1 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) : IsClosedMap f :=
  hf.isClosedMap

/-- ANNS Mini-Exercise I.3.2: projection along a compact factor is closed. -/
theorem mini_exercise_3_2 {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] : IsClosedMap (Prod.fst : X × K → X) :=
  isClosedMap_fst_of_compactSpace

/-- ANNS Theorem I.3.8, including uniqueness and convergence from every starting point.
The nonnegative Lipschitz constant also permits the harmless case `K = 0`. -/
theorem theorem_3_8 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (f : X → X) {K : NNReal} (hf : ContractingWith K f) :
    ∃ x : X, f x = x ∧ (∀ y, f y = y → y = x) ∧
      ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) := by
  refine ⟨hf.fixedPoint f, hf.fixedPoint_isFixedPt, ?_, ?_⟩
  · intro y hy
    exact hf.fixedPoint_unique hy
  · exact hf.tendsto_iterate_fixedPoint

/-- ANNS Mini-Exercise I.3.9, with the real contraction constant used in the text. -/
theorem mini_exercise_3_9 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (f : X → X) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : ∀ x y, dist (f x) (f y) ≤ r * dist x y) :
    ∃ x : X, f x = x ∧ (∀ y, f y = y → y = x) ∧
      ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) :=
  theorem_3_8 f (K := ⟨r, hr0.le⟩) ⟨hr1, LipschitzWith.of_dist_le_mul hf⟩

/-- The two-point estimate in Appendix Lemma A.3.1, used in the solution to I.3.9. -/
theorem mini_exercise_3_9_distance_estimate {X : Type*} [MetricSpace X]
    (f : X → X) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : ∀ x y, dist (f x) (f y) ≤ r * dist x y) (x y : X) :
    dist x y ≤ (dist x (f x) + dist y (f y)) / (1 - r) := by
  have hc : ContractingWith (⟨r, hr0.le⟩ : NNReal) f :=
    ⟨hr1, LipschitzWith.of_dist_le_mul hf⟩
  exact hc.dist_inequality x y

/-- ANNS Lemma I.3.12: a paracompact Hausdorff space is normal (indeed T4). -/
theorem lemma_3_12 (X : Type*) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] : T4Space X := inferInstance

/-- ANNS Lemma I.3.13: closure commutes with a locally finite union. -/
theorem lemma_3_13 {X ι : Type*} [TopologicalSpace X] {s : ι → Set X}
    (hs : LocallyFinite s) : closure (⋃ i, s i) = ⋃ i, closure (s i) := by
  exact hs.closure_iUnion

/-- ANNS Lemma I.3.15, with the book's definition of properness (compact preimages).
The closed-map hypothesis is explicit; no local compactness hypothesis is added. -/
theorem lemma_3_15 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {f : X → Y} (hf : Continuous f) (hc : IsClosedMap f) :
    (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) ↔
      ∀ y : Y, IsCompact (f ⁻¹' {y}) := by
  constructor
  · intro h y
    exact h {y} isCompact_singleton
  · intro h K hK
    exact (isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf,hc,h⟩).isCompact_preimage hK

/-- ANNS Mini-Exercise I.3.16(i). The compact-preimage hypothesis is the book's
definition of properness. Only the target needs to be locally compact Hausdorff. -/
theorem mini_exercise_3_16_i {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] {f : X → Y} (hf : Continuous f)
    (hp : ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) : IsClosedMap f :=
  (isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun {K} hK => hp K hK⟩).isClosedMap

/-- ANNS Mini-Exercise I.3.16(ii), a continuous proper bijection is a homeomorphism. -/
theorem mini_exercise_3_16_ii {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] {f : X → Y} (hf : Continuous f)
    (hp : ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) (hb : Function.Bijective f) :
    IsHomeomorph f :=
  isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hf, mini_exercise_3_16_i hf hp, hb⟩

end ANNS.ChapterI
