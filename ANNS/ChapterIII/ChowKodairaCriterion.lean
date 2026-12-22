module

public import ANNS.ChapterIII.KodairaAlgebraicImage
public import ANNS.ChapterIII.ChowKahler

/-! # ANNS v1.2 pp.484, 511–512. Positive line bundles and projective algebraicity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ProjectiveAtlas ProjectiveMetric HolBundle HolBundle.Presentation
open AnalyticGeometry KodairaEmbedding

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ}


theorem positive_hyperplane {f : A.object ⟶ target n} (hf : ProperEmbedding f) :
    ∃ (L : HolBundle.Object A 1) (h : L.data.Metric), h.IsPositive := by
  have hu : A.ProperEmbedding (standard n) f.val.base := (atlas_iff f).mp hf
  exact ⟨_,_,Induced.positive (X:=TopCat.of X) (F:=f.val.base) hu.immersion⟩

theorem Projective.positive_line (hp : Projective A.object) :
    ∃ (L : HolBundle.Object A 1) (h : L.data.Metric), h.IsPositive := by
  obtain ⟨_,_,hf⟩ := hp
  exact positive_hyperplane hf

theorem Projective.metric_of_atlas (hp : Projective A.object) {m : ℕ} (a : A.Pure m) :
    ∃ g : Fundamental.Metric a, g.Kahler := by
  obtain ⟨n,f,hf⟩ := hp
  have hu : A.ProperEmbedding (standard n) f.val.base := (atlas_iff f).mp hf
  exact ⟨_,Induced.normalized_kahler (X:=TopCat.of X) (F:=f.val.base) hu.immersion a⟩

/-- The reduced equations exhibit a projective embedding even before
we use compactness or any countability on X. -/
theorem Algebraic.projective {S : LocRingSpC} (ha : Algebraic S) : Projective S := by
  obtain ⟨n,k,P,_,⟨e⟩⟩ := ha
  let J := vanishing (target n) (zeros P)
  exact ⟨n,_,precompose e ((presentation_iff J.inclusionMap).mpr J.presentation)⟩

variable [T2Space X] [CompactSpace X]

theorem positive_iff_algebraic :
    (∃ (L : HolBundle.Object A 1) (h : L.data.Metric), h.IsPositive) ↔ Algebraic A.object := by
  constructor
  · rintro ⟨L,h,hp⟩
    exact algebraic_of_positive L ⟨h,hp⟩
  exact fun h ↦ h.projective.positive_line

theorem positive_iff_projective :
    (∃ (L : HolBundle.Object A 1) (h : L.data.Metric), h.IsPositive) ↔ Projective A.object :=
  ⟨fun p ↦ (positive_iff_algebraic.mp p).projective, fun p ↦ p.positive_line⟩

end ANNS.ChapterIII.ComplexGeometry.Chow
