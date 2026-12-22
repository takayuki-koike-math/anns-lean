module

public import ANNS.ChapterIII.SurfaceBranchSimple

/-! # ANNS III.2.71–72. The points still requiring separation -/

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
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence
variable {K : Set R.space}

/-- The support germ is a single point. -/
def PointAt (W : Set R.space) (x : R.space) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∈ W → z = x

/-- Point germs and ordinary crossings can be handled by a single blowup. -/
def PreparedAt (R : LocRingSpC) (W : Set R.space) (x : R.space) : Prop :=
  PointAt (R := R) W x ∨ NormalAt R W x

def remaining (R : LocRingSpC) (W : Set R.space) : Set R.space :=
  {z | z ∈ W ∧ ¬ SimpleAt R W z}

theorem prepared_pull [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (a : PreparedAt R W (i.val.base y)) : PreparedAt T (i.val.base ⁻¹' W) y := by
  rcases a with h|h
  · left
    filter_upwards [(i.val.base.hom.continuous.continuousAt (x := y)).eventually h] with w hw
    exact fun e => hi.base_open.injective (hw e)
  exact Or.inr (normal_pull i h)

theorem prepared_away (b : Over π E) (hy : π.val.base y ∉ E)
    (a : PreparedAt R W (π.val.base y)) : PreparedAt T (π.val.base ⁻¹' W) y := by
  rcases a with h|h
  · left
    filter_upwards [(π.val.base.hom.continuous.continuousAt (x := y)).eventually h] with w hw
    exact fun e => (b.away.injective hy (hw e).symm).symm
  let j := incl π b.analytic
  have := b.open_comp
  let p : (T.restrict (above π b.analytic)).space := (⟨y,hy⟩ : above π b.analytic)
  exact Or.inr (NormalAt.open_image (E := π.val.base ⁻¹' W) (x := p) j
    (normal_pull (y := p) (j ≫ π) (W := W) h))

theorem remaining_pull [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (g : IsComplexSpace T) (hw : AnalyticSubset R W) :
    remaining T (i.val.base ⁻¹' W) ⊆ i.val.base ⁻¹' remaining R W :=
  fun _ hy => ⟨hy.1,fun a => hy.2 (SimpleAt.open_pull i h g hw a)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
