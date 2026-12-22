module

public import ANNS.ChapterIII.ResolutionOpenUniversal
public import ANNS.ChapterIII.RelativePoint

/-! # ANNS III.2.71–72. Changing the coordinates of a point blow-up on the inverse image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
open PointChart Atlas PointBlowup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Atlas X} {B : Atlas Y} {p : X} {q : Y}

theorem square_charts [T2Space X] [T2Space Y]
    (j : M.object ⟶ B.object) [LocallyRingedSpace.IsOpenImmersion j.val]
    (c : Center M p n) (d : Center B q m) (e : j.val.base p = q) :
    Nonempty (Square j c.morphism d.morphism) := by
  obtain ⟨F,hF⟩ := ChartMap.exists_of_open (A := M) (B := B) j p
  have eq : F.e p = q := (hF p).trans e
  clear e
  subst q
  obtain ⟨D⟩ := F.induced_square c j hF
  obtain ⟨u,hu⟩ := d.all_coordinates (F.pushCenter c)
  rw [← hu]
  exact D.change_total u

theorem square_chart [T2Space Y] [SecondCountableTopology Y]
    (j : T ⟶ B.object) [LocallyRingedSpace.IsOpenImmersion j.val]
    (d : Center B q m) {y : T.space} (e : j.val.base y = q) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), Stage ρ {y} ∧ Nonempty (Square j ρ d.morphism) := by
  have h := manifold j B.manifold
  let := h.hausdorff
  have hy : h.chart.dimension y = m+1 := by
    apply h.chart.dimension_iff.mpr
    apply (ModeledAt.open_iff j).mp
    rw [e,← d.dimension]
    exact B.modeledAt q
  let f := h.chart.identification
  have := iso_open f
  have := comp_open f.hom j
  obtain ⟨D⟩ := square_charts (f.hom ≫ j) (origin h hy) d e
  exact ⟨_,blowdown h hy,.point h hy,Square.pre_iso f j D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
