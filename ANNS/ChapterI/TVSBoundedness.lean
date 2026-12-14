module

public import ANNS.ChapterI.DualPairs
public import ANNS.ChapterI.TopologicalVectorSpaces
public import Mathlib.Analysis.LocallyConvex.Bounded

/-! # ANNS I.6.33–36: TVS boundedness

ANNS asks for one positive real dilation of each zero neighborhood. mathlib
asks that all sufficiently large scalar dilations contain the set. The first
result proves their equivalence using balanced zero neighborhoods.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace ANNS.TVS

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The exact positive-real-dilation definition in I.6.33. -/
def Bounded (B : Set V) : Prop :=
  ∀ U ∈ 𝓝 (0 : V), ∃ t : ℝ, 0 < t ∧ B ⊆ (t : ℂ) • U

/-- ANNS boundedness agrees with von Neumann boundedness, without Hausdorffness. -/
theorem bounded_iff_isVonNBounded [ContinuousSMul ℂ V] (B : Set V) :
    Bounded B ↔ Bornology.IsVonNBounded ℂ B := by
  constructor
  · intro h U hU
    obtain ⟨W, ⟨hW, hb⟩, hsub⟩ := (nhds_basis_balanced ℂ V).mem_iff.mp hU
    obtain ⟨t, ht, hB⟩ := h W hW
    apply absorbs_iff_norm.mpr
    refine ⟨t, fun c hc ↦ ?_⟩
    have htc : ‖(t : ℂ)‖ ≤ ‖c‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using hc
    exact hB.trans ((hb.smul_mono htc).trans (smul_set_mono hsub))
  · intro h U hU
    obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h hU)
    refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hr _ ?_⟩
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_le_one (le_max_right r 1))] using le_max_left r 1

/-- All defining seminorms are bounded on a TVS bounded set, and conversely. -/
theorem bounded_iff_seminorm_bddAbove {ι : Type*} {p : ι → Seminorm ℂ V}
    (hp : WithSeminorms p) (B : Set V) :
    Bounded B ↔ ∀ i, BddAbove (p i '' B) := by
  let : ContinuousSMul ℂ V := hp.continuousSMul
  exact (bounded_iff_isVonNBounded B).trans hp.isVonNBounded_iff_seminorm_bddAbove

/-- A strict positive bound formulation also handles empty sets and empty families. -/
theorem bounded_iff_seminorm_bounded {ι : Type*} {p : ι → Seminorm ℂ V}
    (hp : WithSeminorms p) (B : Set V) :
    Bounded B ↔ ∀ i, ∃ C > 0, ∀ x ∈ B, p i x < C := by
  let : ContinuousSMul ℂ V := hp.continuousSMul
  exact (bounded_iff_isVonNBounded B).trans hp.isVonNBounded_iff_seminorm_bounded

end ANNS.TVS

namespace ANNS.ChapterI

/-- I.6.33: TVS boundedness, with the source's positive real dilations. -/
abbrev definition_6_33 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (B : Set V) := TVS.Bounded B

/-- I.6.34: the term TVS bounded is the usual von Neumann notion. -/
theorem remark_6_34 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [ContinuousSMul ℂ V] (B : Set V) :
    TVS.Bounded B ↔ Bornology.IsVonNBounded ℂ B := TVS.bounded_iff_isVonNBounded B

/-- I.6.36: each defining seminorm has finite upper bound on the set. -/
theorem mini_6_36 {V ι : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {p : ι → Seminorm ℂ V} (hp : WithSeminorms p) (B : Set V) :
    TVS.Bounded B ↔ ∀ i, BddAbove (p i '' B) := TVS.bounded_iff_seminorm_bddAbove hp B

/-- I.6.36 with explicit positive witnesses, including all empty-set edge cases. -/
theorem mini_6_36_bounds {V ι : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {p : ι → Seminorm ℂ V} (hp : WithSeminorms p) (B : Set V) :
    TVS.Bounded B ↔ ∀ i, ∃ C > 0, ∀ x ∈ B, p i x < C := TVS.bounded_iff_seminorm_bounded hp B

end ANNS.ChapterI
