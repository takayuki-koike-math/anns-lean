module

public import ANNS.ChapterIII.SurfaceLocusDecrease

/-! # ANNS III.2.71–72. A finite sequence of point blowups supported on the nonprincipal locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}
variable {π : T ⟶ R} {ρ : S ⟶ T} {y : T.space}

/-- A point sequence stops when all stalks are principal. Each centre is
a nonprincipal point of the current total transform. -/
inductive PointSequence : {R T : LocRingSpC} → DefiningIdeal R → (T ⟶ R) → ℕ → Prop
  | stop {R : LocRingSpC} {I : DefiningIdeal R} (h : IsComplexManifold R)
      (done : ∀ x, (I.atPoint x).IsPrincipal) : PointSequence I (𝟙 R) 0
  | next {R T : LocRingSpC} {I : DefiningIdeal R} {x : R.space} {n : ℕ}
      (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1) (hx : x ∈ bad I)
      {π : T ⟶ blowup h hp} (tail : PointSequence (extendIdeal (blowdown h hp) I) π n) :
      PointSequence I (π ≫ blowdown h hp) (1+n)

namespace PointSequence

theorem smooth (a : PointSequence I π n) : IsComplexManifold T := by
  induction a with
  | stop h _ => exact h
  | next _ _ _ _ ih => exact ih

theorem principal (a : PointSequence I π n) (z : T.space) :
    ((extendIdeal π I).atPoint z).IsPrincipal := by
  induction a with
  | stop h hp => exact principal_extended _ _ (hp z)
  | next _ _ _ _ ih =>
    rw [extend_comp]
    exact ih z

theorem steps (a : PointSequence I π n) (hw : bad I ⊆ W) : Steps π W n := by
  induction a with
  | stop h _ => exact Steps.identity (example_2_31_i h) (Components.manifold_reduced h) _
  | next h hp hx _ ih =>
    exact (Steps.point h hp (hw hx)).comp
      (ih ((bad_image (blowdown h hp)).trans (preimage_mono hw)))

end PointSequence

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
