module

public import ANNS.ChapterI.ContinuousDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # ANNS I.6.12: Schauder's theorem

The forward implication uses Arzelà–Ascoli on the compact closure of the image of
the unit ball. The reverse implication uses the isometric embedding into the bidual.
-/

@[expose] public section

open Set Topology Metric
open scoped BoundedContinuousFunction

namespace ANNS.Dual

/-- Total boundedness transfers along a comparison of distances, even if the indexing
maps are not injective. -/
theorem totallyBounded_range_of_dist_le {ι A B : Type*} [PseudoMetricSpace A]
    [MetricSpace B] (r : ι → A) (s : ι → B) (hr : TotallyBounded (Set.range r))
    (h : ∀ i j, dist (s i) (s j) ≤ dist (r i) (r j)) :
    TotallyBounded (Set.range s) := by
  classical
  let q : Set.range r → ι := fun x ↦ Classical.choose x.property
  have hq (x : Set.range r) : r (q x) = x := Classical.choose_spec x.property
  let f : Set.range r → B := fun x ↦ s (q x)
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [hq, NNReal.coe_one, one_mul, Subtype.dist_eq] using h (q x) (q y)
  have hu : TotallyBounded (Set.univ : Set (Set.range r)) := by
    have he : (Subtype.val : Set.range r → A) ⁻¹' Set.range r = Set.univ := by
      ext x; simp
    rw [← he]
    exact totallyBounded_preimage isUniformEmbedding_subtypeVal.isUniformInducing hr
  have heq : f '' Set.univ = Set.range s := by
    ext b
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨q x, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨r i, ⟨i, rfl⟩⟩, Set.mem_univ _, ?_⟩
      apply dist_eq_zero.mp
      apply le_antisymm _ dist_nonneg
      simpa only [hq, dist_self] using h (q ⟨r i, ⟨i, rfl⟩⟩) i
  rw [← heq]
  exact hu.image hf.uniformContinuous

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Arzelà–Ascoli on the compact image of a ball proves compactness of the transpose. -/
theorem isCompactOperator_transpose (T : X →L[ℂ] Y) (hT : IsCompactOperator T) :
    IsCompactOperator (transpose T) := by
  let K := closure (T '' closedBall 0 1)
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := closedBall (0 : StrongDual ℂ Y) 1
  let r : B → K →ᵇ ℂ := fun φ ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun y ↦ φ.val y.val, φ.val.continuous.comp continuous_subtypeVal⟩
  have hnorm (φ : B) : ‖φ.val‖ ≤ 1 := by
    have h : φ.val ∈ closedBall (0 : StrongDual ℂ Y) 1 := φ.property
    simpa only [mem_closedBall, dist_zero_right] using h
  have hlip (φ : B) : LipschitzWith 1 (r φ) := by
    have hn : ‖φ.val‖₊ ≤ 1 := by exact_mod_cast hnorm φ
    change LipschitzWith 1 (fun x : K ↦ φ.val x.val)
    simpa only [one_mul, Function.comp_def] using
      (φ.val.lipschitzWith.weaken hn).comp (LipschitzWith.subtypeVal K)
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hequi : Equicontinuous ((↑) : Set.range r → K → ℂ) := by
    apply (LipschitzWith.uniformEquicontinuous _ 1 ?_).equicontinuous
    rintro ⟨f, φ, rfl⟩
    exact hlip φ
  have hbdd : ∀ (f : K →ᵇ ℂ) (x : K), f ∈ Set.range r → f x ∈ closedBall 0 M := by
    rintro _ x ⟨φ, rfl⟩
    change dist (φ.val x.val) 0 ≤ M
    rw [dist_zero_right]
    exact (φ.val.le_opNorm x.val).trans (by
      calc
        ‖φ.val‖ * ‖x.val‖ ≤ 1 * ‖x.val‖ := mul_le_mul_of_nonneg_right (hnorm φ) (norm_nonneg _)
        _ ≤ M := by simpa using hM x.val x.property)
  have hr : TotallyBounded (Set.range r) :=
    (BoundedContinuousFunction.arzela_ascoli (closedBall 0 M) (isCompact_closedBall 0 M)
      (Set.range r) hbdd hequi).totallyBounded.subset subset_closure
  have hs := totallyBounded_range_of_dist_le r (fun φ : B ↦ transpose T φ.val) hr (by
    intro φ ψ
    rw [dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm dist_nonneg
    intro x hx
    let z : K := ⟨T x, subset_closure ⟨x, by simp [hx], rfl⟩⟩
    have hd := BoundedContinuousFunction.dist_coe_le_dist (f := r φ) (g := r ψ) z
    change dist (φ.val (T x)) (ψ.val (T x)) ≤ dist (r φ) (r ψ) at hd
    change ‖φ.val (T x) - ψ.val (T x)‖ ≤ dist (r φ) (r ψ)
    simpa only [dist_eq_norm] using hd)
  have heq : Set.range (fun φ : B ↦ transpose T φ.val) = transpose T '' closedBall 0 1 := by
    ext φ
    exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.val, ψ.property, hψ⟩,
      fun ⟨ψ, hψ, he⟩ ↦ ⟨⟨ψ, hψ⟩, he⟩⟩
  rw [heq] at hs
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (transpose T).toLinearMap (by norm_num : (0 : ℝ) < 1)).mpr
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_closure.mpr hs, isClosed_closure.isComplete⟩

/-- Compactness descends from the bidual because the canonical embedding is closed and isometric. -/
theorem isCompactOperator_of_transpose [CompleteSpace Y] (T : X →L[ℂ] Y)
    (hT : IsCompactOperator (transpose T)) : IsCompactOperator T := by
  let JX := NormedSpace.inclusionInDoubleDual ℂ X
  let JY := NormedSpace.inclusionInDoubleDual ℂ Y
  have hc : IsCompactOperator ((transpose (transpose T)).comp JX) :=
    (isCompactOperator_transpose (transpose T) hT).comp_clm JX
  have heq : (transpose (transpose T)).comp JX = JY.comp T := by
    ext x φ
    rfl
  rw [heq] at hc
  obtain ⟨K, hK, hKN⟩ := hc
  have hJ : Topology.IsClosedEmbedding JY :=
    (ANNS.ChapterI.mini_6_10_ii (X := Y)).isClosedEmbedding
  exact ⟨JY ⁻¹' K, hJ.isCompact_preimage hK, hKN⟩

end ANNS.Dual

namespace ANNS.ChapterI

/-- I.6.12 (Schauder): a continuous linear map is compact iff its transpose is compact.
Only the codomain needs to be complete. -/
theorem theorem_6_12 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    IsCompactOperator T ↔ IsCompactOperator (Dual.transpose T) :=
  ⟨Dual.isCompactOperator_transpose T, Dual.isCompactOperator_of_transpose T⟩

end ANNS.ChapterI
