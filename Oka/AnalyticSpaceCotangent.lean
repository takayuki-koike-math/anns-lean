module

public import Oka.AnalyticSpaceImmersionCriterion
public import Mathlib.Algebra.Module.SpanRankOperations

/-! Intrinsic embedding dimension: the cotangent dimension over the residue field, canonically the complex numbers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open IsLocalRing

def embeddingDimension (x : X) : ℕ := (maximalIdeal (X.LocalRing x)).spanFinrank

theorem dimension_cotangent (x : X) :
    embeddingDimension x =
      Module.finrank (ResidueField (X.LocalRing x)) (CotangentSpace (X.LocalRing x)) :=
  spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _

def residueFieldEquiv (x : X) : ResidueField (X.LocalRing x) ≃+* ℂ :=
  let e : maximalIdeal (X.LocalRing x) = RingHom.ker (X.residue x) :=
    Ideal.ext (maximal_iff x)
  (Ideal.quotEquivOfEq e).trans
    (RingHom.quotientKerEquivOfSurjective fun z => ⟨_,X.residue_scalar x z⟩)

theorem map_maximal {f : X ⟶ Y} (h : UnramifiedAt f x) :
    Ideal.map (f.stalkMap x) (maximalIdeal (Y.LocalRing (f.base x))) =
      maximalIdeal (X.LocalRing x) := by
  apply le_antisymm _ h
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro s t
  exact (maximal_iff x _).mpr ((f.residue x s).trans ((maximal_iff _ s).mp t))

theorem UnramifiedAt.dimension_le {f : X ⟶ Y} (h : UnramifiedAt f x) :
    embeddingDimension x ≤ embeddingDimension (f.base x) := by
  unfold embeddingDimension
  rw [← map_maximal h]
  exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)

theorem minimal_parameters (x : X) :
    ∃ r : Fin (embeddingDimension x) → X.LocalRing x,
      Ideal.span (Set.range r) = maximalIdeal (X.LocalRing x) := by
  let K := maximalIdeal (X.LocalRing x)
  obtain ⟨s,h,e⟩ := (IsNoetherian.noetherian K).exists_span_finset_card_eq_spanFinrank
  let i : Fin (embeddingDimension x) ≃ s := (Fintype.equivFinOfCardEq
    (show Fintype.card s = embeddingDimension x from (Fintype.card_coe s).trans h)).symm
  refine ⟨Subtype.val ∘ i,?_⟩
  rw [Set.range_comp,i.surjective.range_eq,Set.image_univ,Subtype.range_val]
  exact e
end Oka.Grauert.AnalyticSpace
