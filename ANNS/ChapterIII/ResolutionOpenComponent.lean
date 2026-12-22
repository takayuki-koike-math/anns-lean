module

public import ANNS.ChapterIII.ResolutionOpenSteps

/-! # ANNS III.2.71–72. An irreducible germ on a component equals the component germ -/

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
variable [LocallyRingedSpace.IsOpenImmersion i.val]
open Components
variable {x : R.space}

theorem germ_on_component (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (hz : Z ∈ components R W) (hx : x ∈ Z)
    (a : Branches.Irreducible R x (setGerm R x W)) :
    setGerm R x W = setGerm R x Z := by
  let J := {B : components R W // B.val ≠ Z}
  let f : J → Set R.space := fun j => j.val.val
  have hf : LocallyFinite f := (locally_finite h hw).comp_injective
    (show Function.Injective (Subtype.val : J → components R W) from Subtype.val_injective)
  let U := ⋃ j, f j
  have hu := Weil.locally_finite_union h f hf (fun j => j.val.property.1.1)
  have eq : W = Z ∪ U := by
    ext y
    constructor
    · intro hy
      obtain ⟨B,hb,hyb⟩ := mem_sUnion.mp ((cover h hw).ge hy)
      by_cases e : B = Z
      · exact Or.inl (e ▸ hyb)
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨B,hb⟩,e⟩,hyb⟩)
    rintro (hy|hy)
    · exact hz.1.2.2 hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact j.val.property.1.2.2 hj
  have eg : setGerm R x W = setGerm R x Z ⊔ setGerm R x U :=
    (congrArg (setGerm R x) eq).trans (Branches.set_union x Z U)
  rcases a.2.2 _ _ (Branches.analytic_germ hz.1.1 x) (Branches.analytic_germ hu x) eg with e|e
  · exact e
  have k : Z ⊆ U := by
    apply hz.1.2.1.identity h hz.1.1 hu hx
    filter_upwards [setGerm_eq.mp e] with y hy
    exact fun h' => hy.mp (hz.1.2.2 h')
  obtain ⟨p,hp,ha⟩ := uncovered h hw hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (k hp)
  exact False.elim (j.property (ha _ j.val.property hj))

theorem smooth_component (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (hz : Z ∈ components R W) (hx : x ∈ Z)
    (a : SmoothLocus.At R W x n) : SmoothLocus.At R Z x n := by
  have e := germ_on_component h hw hz hx (a.irreducible h (Branches.analytic_germ hw x))
  exact (SmoothLocus.congr (setGerm_eq.mp e)).mp a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
