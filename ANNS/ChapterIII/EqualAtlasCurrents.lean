module

public import ANNS.ChapterIII.AtlasPotential

/-! # ANNS III.2.100. Equivalent potential germs exactly characterize equality of the local coefficient currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

theorem equal_chart (hu : Valid A U u) (hv : Valid A U v) (ha : A.Admits a)
    (he : ∀ x ∈ U,SameAt A x u v) :
    localCurrent a U u = localCurrent a U v := by
  obtain ⟨r,⟨_,hr,h⟩,_⟩ := glue hv.dense he
  apply (PotentialCurrent.current_eq (hu.local ha) (hv.local ha)).mpr
  exact ⟨r ∘ a.e.symm,pluri_chart_on ha hr,fun _ hz ↦ h hz.2⟩

theorem of_equal_chart (hu : Valid A U u) (hv : Valid A U v) (ha : A.Admits a)
    (he : localCurrent a U u = localCurrent a U v) (hx : x ∈ U) (hs : x ∈ a.e.source) :
    SameAt A x u v := by
  obtain ⟨r,hr,h⟩ := (PotentialCurrent.current_eq (hu.local ha) (hv.local ha)).mp he
  refine ⟨r ∘ a.e,?_⟩
  filter_upwards [U.isOpen.mem_nhds hx,a.e.open_source.mem_nhds hs] with y hy hy'
  have hm : a.e y ∈ region a U := mem_coords hy' hy
  constructor
  · apply (pluri_iff ha hy').mpr
    apply (hr _ hm).congr
    filter_upwards [a.e.open_target.mem_nhds hm.1] with z hz
    simp only [Hypersurface.lift,Function.comp_apply,a.e.right_inv hz]
  · have hf := h hm
    simpa only [Pi.add_apply,Function.comp_apply,Plane.ofReal,a.e.left_inv hy'] using hf

theorem currents_iff (hu : Valid A U u) (hv : Valid A U v) :
    (∀ a : Chart X,A.Admits a → localCurrent a U u = localCurrent a U v) ↔
      ∀ x ∈ U,SameAt A x u v :=
  ⟨fun h x hx ↦ of_equal_chart hu hv (A.admits_chart x) (h _ (A.admits_chart x)) hx (A.mem x),
    fun he _ ha ↦ equal_chart hu hv ha he⟩

theorem overlap (hu : Valid A U u) (hv : Valid A V v) (ha : A.Admits a)
    (he : ∀ z ∈ U, z ∈ V → SameAt A z u v) :
    PotentialCurrent.restrict (region_le a (inf_le_left (a := U) (b := V))) (localCurrent a U u) =
    PotentialCurrent.restrict (region_le a inf_le_right) (localCurrent a V v) := by
  rw [hu.restriction ha inf_le_left,hv.restriction ha inf_le_right]
  exact equal_chart (hu.mono inf_le_left) (hv.mono inf_le_right) ha
    (fun _ hz ↦ he _ hz.1 hz.2)

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
