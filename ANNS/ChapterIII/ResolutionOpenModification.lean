module

public import ANNS.ChapterIII.ResolutionOpenBase

/-! # ANNS III.2.71–72. The restriction of a proper modification -/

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

theorem away (D : Square i ρ π) (a : Over π W) : Away ρ (i.val.base ⁻¹' W) := by
  let j := Modification.incl ρ (analytic_preimage a.analytic i)
  have := comp_open j D.lift
  refine ⟨_,j,inferInstance,OpenLift.incl_range _ _,?_⟩
  have u := a.away.test (j ≫ D.lift) (by
    intro x
    change π.val.base (D.lift.val.base (j.val.base x)) ∉ W
    rw [D.point]
    exact x.property)
  rw [Category.assoc,D.comm,← Category.assoc] at u
  exact open_of_comp _ u

theorem modification (D : Square i ρ π) (a : Over π W) :
    Over ρ (i.val.base ⁻¹' W) := by
  refine ⟨space_out D.lift a.source,space_out i a.target,
    ReducedFunctions.reduced_open D.lift a.sourceReduced,
    ReducedFunctions.reduced_open i a.targetReduced,proper D a.target a.proper,
    onto D a.onto,analytic_preimage a.analytic i,?_,away D a⟩
  rw [← preimage_compl,D.compare_set]
  exact dense_open D.lift a.dense

theorem empty (D : Square i ρ π) (a : Over π ∅) : Over ρ ∅ :=
  modification D a

theorem smooth [LocallyRingedSpace.IsOpenImmersion b.val] (a : Smooth R W) :
    Smooth L (b.val.base ⁻¹' W) := by
  refine ⟨analytic_preimage a.1 b,?_⟩
  intro y hy
  obtain ⟨m,hm⟩ := a.2 _ hy
  exact ⟨m,(SmoothLocus.open_iff b _).mp hm⟩

theorem manifold (j : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (k : IsComplexManifold R) : IsComplexManifold L := by
  apply (manifold_iff_nonSingular (space_out j (example_2_31_i k))).mpr
  intro x
  obtain ⟨m,hm⟩ := k.chart (j.val.base x)
  exact ⟨m,(ModeledAt.open_iff j).mp hm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
