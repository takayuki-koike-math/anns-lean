module

public import ANNS.ChapterIII.ResolutionOpenComponent

/-! # ANNS III.2.71–72. Simple normal crossings on an arbitrary open subspace -/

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

theorem component_over (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (ha : A ∈ components T (i.val.base ⁻¹' W)) :
    ∃ Z ∈ components R W, A ∈ components T (i.val.base ⁻¹' Z) := by
  let F (Z : components R W) := i.val.base ⁻¹' Z.val
  have hf : LocallyFinite F := (locally_finite h hw).preimage_continuous (embedding i).continuous
  have he : A ⊆ ⋃ Z, F Z := by
    intro x hx
    obtain ⟨Z,hz,hy⟩ := mem_sUnion.mp ((cover h hw).ge (ha.1.2.2 hx))
    exact mem_iUnion.mpr ⟨⟨Z,hz⟩,hy⟩
  obtain ⟨Z,hz⟩ := ha.1.2.1.member (space_out i h) ha.1.1 hf
    (fun z => analytic_preimage z.property.1.1 i) he
  refine ⟨Z.val,Z.property,⟨ha.1.1,ha.1.2.1,hz⟩,?_⟩
  intro B hb hB
  exact ha.2 ⟨hb.1,hb.2.1,hb.2.2.trans (preimage_mono Z.property.1.2.2)⟩ hB

theorem simple (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Simple R W) : Simple T (i.val.base ⁻¹' W) := by
  have h := a.1.1.1
  have hw := a.1.1.2.1
  have k := example_2_31_i h
  refine ⟨⟨⟨manifold i h,analytic_preimage hw i,?_⟩,
    fun y hy => normal_pull i (a.1.2 _ hy)⟩,?_⟩
  · intro y hy
    rw [← codim_open i]
    exact a.1.1.2.2 _ hy
  intro B hb y hy
  obtain ⟨Z,hz,he⟩ := component_over (i := i) k hw hb
  obtain ⟨n,hn⟩ := a.2 _ hz _ (he.1.2.2 hy)
  exact ⟨n,smooth_component (space_out i k) (analytic_preimage hz.1.1 i) he hy
    ((SmoothLocus.open_iff i _).mp hn)⟩

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem simple_square (D : Square i ρ π) (a : Simple G (π.val.base ⁻¹' W)) :
    Simple S (ρ.val.base ⁻¹' (i.val.base ⁻¹' W)) := by
  rw [D.compare_set]
  exact simple D.lift a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
