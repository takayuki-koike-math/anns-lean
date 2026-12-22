module

public import ANNS.ChapterIII.SurfaceSequenceNear

/-! # ANNS III.2.71–72. Detecting a smooth global component inside a local branch -/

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

/-- A global component squeezed inside an irreducible subgerm of the whole
set must fill that germ. The component need not itself be locally irreducible. -/
theorem branch_sandwich (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (hz : Z ∈ components R W) (hx : x ∈ Z) {P : SetGerm R x}
    (ha : Branches.Irreducible R x P)
    (hl : setGerm R x Z ≤ P) (hr : P ≤ setGerm R x W) :
    setGerm R x Z = P := by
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
      obtain ⟨B,hb,hyb⟩ := mem_sUnion.mp ((Components.cover h hw).ge hy)
      by_cases e : B = Z
      · exact Or.inl (e ▸ hyb)
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨B,hb⟩,e⟩,hyb⟩)
    rintro (hy|hy)
    · exact hz.1.2.2 hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact j.val.property.1.2.2 hj
  have eg : setGerm R x W = setGerm R x Z ⊔ setGerm R x U :=
    (congrArg (setGerm R x) eq).trans (Branches.set_union x Z U)
  rcases ha.cover h (Branches.analytic_germ hz.1.1 x)
      (Branches.analytic_germ hu x) (hr.trans eg.le) with le|le
  · exact le_antisymm hl le
  have k := hz.1.2.1.identity h hz.1.1 hu hx (Germ.coe_le.mp (hl.trans le))
  obtain ⟨p,hp,hp'⟩ := uncovered h hw hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (k hp)
  exact False.elim (j.property (hp' _ j.val.property hj))

theorem smooth_sandwich (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (hz : Z ∈ components R W) (hx : x ∈ Z)
    (hg : Branches.Analytic R x (setGerm R x G)) (hs : SmoothLocus.At R G x n)
    (hl : ∀ᶠ z in 𝓝 x, z ∈ Z → z ∈ G) (hr : ∀ᶠ z in 𝓝 x, z ∈ G → z ∈ W) :
    SmoothLocus.At R Z x n := by
  have e := branch_sandwich h hw hz hx (hs.irreducible h hg)
    (Germ.coe_le.mpr hl) (Germ.coe_le.mpr hr)
  exact (SmoothLocus.congr (setGerm_eq.mp e)).mpr hs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
