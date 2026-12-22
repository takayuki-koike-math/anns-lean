module

public import ANNS.ChapterIII.AnalyticLevelCodimension
public import ANNS.ChapterIII.DimensionOfUnion

/-! # ANNS III.2.103. The dimension of a closed analytic set is realized by a component through the point -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

open Components

theorem finite_maximum (h : IsComplexSpace R) (x : R.space)
    {ι : Type} (F : ι → Set R.space) {I : Set ι} (hf : I.Finite) (hi : I.Nonempty) :
    ∃ i ∈ I,ofGerm R x (setGerm R x (⋃ i ∈ I,F i)) = ofGerm R x (setGerm R x (F i)) := by
  induction I, hf using Set.Finite.induction_on with
  | empty => exact hi.elim fun _ he ↦ he.elim
  | @insert i I _ _ ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨j,hj,e⟩ := ih hI
      rw [Set.biUnion_insert,Dimension.union h,e]
      rcases le_total (ofGerm R x (setGerm R x (F i))) (ofGerm R x (setGerm R x (F j))) with l|l
      · exact ⟨j,mem_insert_of_mem _ hj,max_eq_right l⟩
      exact ⟨i,mem_insert _ _,max_eq_left l⟩
    rw [not_nonempty_iff_eq_empty.mp hI,insert_empty_eq,Set.biUnion_singleton]
    exact ⟨i,mem_singleton _,rfl⟩

theorem realized_component (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hx : x ∈ A) :
    ∃ B ∈ components R A,x ∈ B ∧ atPoint R A x = atPoint R B x := by
  let I := {i : components R A | x ∈ i.val}
  have hl := locally_finite h ha
  have he : A =ᶠ[𝓝 x] ⋃ i ∈ I,i.val := by
    filter_upwards [hl.iInter_compl_mem_nhds (fun i ↦ analytic_closed i.property.1.1) x]
      with y hy
    refine ⟨fun hm ↦ ?_,fun hm ↦ ?_⟩
    · obtain ⟨B,hb,hyb⟩ := mem_sUnion.mp ((cover h ha).ge hm)
      let i : components R A := ⟨B,hb⟩
      have hi : i ∈ I := by_contra fun hn ↦ (mem_iInter₂.mp hy i hn) hyb
      exact mem_iUnion₂.mpr ⟨i,hi,hyb⟩
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hm
    exact i.property.1.2.2 hi
  obtain ⟨B,hb,hy⟩ := mem_sUnion.mp ((cover h ha).ge hx)
  have hn : I.Nonempty := ⟨⟨B,hb⟩,hy⟩
  obtain ⟨i,hi,hd⟩ := finite_maximum h x (fun i : components R A ↦ i.val) (hl.point_finite x) hn
  refine ⟨i.val,i.property,hi,?_⟩
  rw [atPoint,atPoint,Codimension.inside,Codimension.inside,setGerm_eq.mpr he,hd]

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
