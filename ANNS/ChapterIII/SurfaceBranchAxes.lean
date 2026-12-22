module

public import ANNS.ChapterIII.SurfaceBranchCoordinates

/-! # ANNS III.2.71–72. One or two labelled axes in a surface chart -/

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
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}

theorem of_one_axis (h : IsComplexSpace M.object) (hw : AnalyticSubset M.object B)
    (c : Center M p 1) (i : Fin 2) (he : ∀ᶠ z in 𝓝 p, z ∈ B ↔ c.e z i = 0) :
    SimpleAt M.object B p := by
  refine simple_one h hw (normal_of_coord c {i} (Finset.singleton_nonempty _) ?_)
    (axis_in_chart c i he)
  simpa only [Finset.mem_singleton,exists_eq_left] using he

theorem of_axes (h : IsComplexSpace M.object) (hw : AnalyticSubset M.object B)
    (ha : AnalyticSubset M.object C) (c : Center M p 1)
    (he : ∀ᶠ z in 𝓝 p, z ∈ C ↔ c.e z 1 = 0) {P : Prop}
    (hu : ∀ᶠ z in 𝓝 p, z ∈ B ↔ z ∈ C ∨ (P ∧ c.e z 0 = 0)) :
    SimpleAt M.object B p := by
  by_cases hp : P
  · let G : Set X := {z | c.e z 0 = 0}
    have hg : Branches.Analytic M.object p (setGerm M.object p G) :=
      Branches.of_good_single (Atlas.good_pi.mp (c.good c.mem) 0)
        (Eventually.of_forall fun _ => Iff.rfl)
    have ht : NormalAt M.object B p := by
      refine normal_of_coord c Finset.univ Finset.univ_nonempty ?_
      filter_upwards [hu,he] with z hz hze
      rw [hz,hze]
      simp only [hp,true_and,Finset.mem_univ,Fin.exists_fin_two,or_comm]
    apply simple_two h hw ht ha (axis_in_chart c 1 he) hg
      (axis_in_chart c 0 (Eventually.of_forall fun _ => Iff.rfl))
    filter_upwards [hu] with z hz
    exact hz.trans (or_congr Iff.rfl (and_iff_right hp))
  apply of_one_axis h hw c 1
  filter_upwards [hu,he] with z hz hze
  simp only [hz,hze,hp,false_and,or_false]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
