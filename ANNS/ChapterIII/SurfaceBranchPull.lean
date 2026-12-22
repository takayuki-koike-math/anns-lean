module

public import ANNS.ChapterIII.SurfaceBranchSeparate

/-! # ANNS III.2.71–72. The pointwise simple crossing condition and the isomorphism locus -/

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

theorem component_above (π : T ⟶ R) (h : IsComplexSpace R) (g : IsComplexSpace T)
    (hw : AnalyticSubset R W) (ha : A ∈ components T (π.val.base ⁻¹' W)) :
    ∃ Z ∈ components R W, A ∈ components T (π.val.base ⁻¹' Z) := by
  let F (Z : components R W) := π.val.base ⁻¹' Z.val
  have hf : LocallyFinite F := (locally_finite h hw).preimage_continuous π.val.base.hom.continuous
  have he : A ⊆ ⋃ Z, F Z := by
    intro z hz
    obtain ⟨Z,hZ,hy⟩ := mem_sUnion.mp ((Components.cover h hw).ge (ha.1.2.2 hz))
    exact mem_iUnion.mpr ⟨⟨Z,hZ⟩,hy⟩
  obtain ⟨Z,hz⟩ := ha.1.2.1.member g ha.1.1 hf (fun z => analytic_preimage z.property.1.1 π) he
  refine ⟨Z.val,Z.property,⟨ha.1.1,ha.1.2.1,hz⟩,?_⟩
  intro B hb hB
  exact ha.2 ⟨hb.1,hb.2.1,hb.2.2.trans (preimage_mono Z.property.1.2.2)⟩ hB

theorem SimpleAt.open_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (g : IsComplexSpace T)
    (hw : AnalyticSubset R W) (a : SimpleAt R W (i.val.base y)) :
    SimpleAt T (i.val.base ⁻¹' W) y := by
  refine ⟨normal_pull i a.1,?_⟩
  intro B hb hy
  obtain ⟨Z,hz,he⟩ := component_over (i := i) h hw hb
  obtain ⟨n,hn⟩ := a.2 _ hz (he.1.2.2 hy)
  exact ⟨n,smooth_component g (analytic_preimage hz.1.1 i) he hy
    ((SmoothLocus.open_iff i _).mp hn)⟩

theorem SimpleAt.away (b : Over π E) (hw : AnalyticSubset R W)
    (hy : π.val.base y ∉ E) (a : SimpleAt R W (π.val.base y)) :
    SimpleAt T (π.val.base ⁻¹' W) y := by
  let j := incl π b.analytic
  have := b.open_comp
  let p : (T.restrict (above π b.analytic)).space := (⟨y,hy⟩ : above π b.analytic)
  refine ⟨NormalAt.open_image (E := π.val.base ⁻¹' W) (x := p) j
    (normal_pull (y := p) (j ≫ π) (W := W) a.1),?_⟩
  intro B hb hB
  obtain ⟨Z,hz,he⟩ := component_above π b.target b.source hw hb
  obtain ⟨n,hn⟩ := a.2 _ hz (he.1.2.2 hB)
  exact ⟨n,smooth_component b.source (analytic_preimage hz.1.1 π) he hB
    (SmoothLocus.open_image (n := n) (x := p) j (π.val.base ⁻¹' Z)
      ((SmoothLocus.open_iff (n := n) (x := p) (j ≫ π) Z).mp hn))⟩

theorem of_simple (a : Simple R W) (hx : x ∈ W) : SimpleAt R W x :=
  ⟨a.1.2 x hx,fun _ hZ h => a.2 _ hZ _ h⟩

theorem simple_of_points (h : Codimension.Hypersurface R W)
    (a : ∀ z ∈ W, SimpleAt R W z) : Simple R W :=
  ⟨⟨h,fun z hz => (a z hz).1⟩,fun _ hb z hz => (a z (hb.1.2.2 hz)).2 _ hb hz⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
