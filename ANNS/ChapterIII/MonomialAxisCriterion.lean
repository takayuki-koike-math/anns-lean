module

public import ANNS.ChapterIII.MonomialAxisSimple
public import ANNS.ChapterIII.GradientGermDifference

/-! # ANNS III.2.71–72. Recovering analyticity from coordinate charts alone -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches
variable {A B : Set R.space}

theorem plane_analytic (Ω : Opens (H m)) (i : Fin m) :
    AnalyticSubset (model Ω) (plane Ω i) := by
  intro z
  refine ⟨⊤,trivial,1,fun _ => coord Ω i,fun y => ?_⟩
  have he : (model Ω).value y (coord Ω i) = (show Ω from y.val).val i :=
    coord_value (Ω := Ω) y.val i
  exact ⟨fun hy _ => he.trans hy,fun h => he.symm.trans (h 0)⟩

theorem of_axes (h : IsComplexManifold R) (a : ∀ x, Nonempty (Axes D x)) : Boundary D := by
  refine ⟨h,fun i => analytic_all.mpr fun x => ?_,a⟩
  obtain ⟨u⟩ := a x
  have hr := example_2_31_i (example_2_3_domain u.dom)
  rw [← u.here]
  apply ANNS.ChapterIII.GradientGraph.analytic_of_open (example_2_31_i h) hr u.map
  apply analytic_germ
  by_cases hi : x ∈ D i
  · have he : u.map.val.base ⁻¹' D i = plane u.dom (u.slot ⟨i,hi⟩) := Set.ext (u.on hi)
    rw [he]
    exact plane_analytic _ _
  have he : u.map.val.base ⁻¹' D i = ∅ := eq_empty_iff_forall_notMem.mpr (u.off hi)
  rw [he]
  exact finite_analytic hr finite_empty

theorem criterion (h : IsComplexManifold R) :
    Boundary D ↔ ∀ x, Nonempty (Axes D x) := ⟨Boundary.charts,of_axes h⟩

theorem coordinate_boundary (Ω : Opens (H m)) :
    Boundary (plane Ω) := by
  refine ⟨example_2_3_domain Ω,plane_analytic Ω,fun x => ?_⟩
  let s : through (plane Ω) x ↪ Fin m :=
    ⟨fun i => i.val,fun _ _ h => Subtype.ext h⟩
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 _ : model Ω ⟶ model Ω).val :=
    iso_open (Iso.refl (model Ω))
  exact axes_of_local (closed_plane Ω) (𝟙 (model Ω)) x rfl s
    (fun _ => Eventually.of_forall fun _ => Iff.rfl)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
