module

public import ANNS.ChapterIII.LocalBlowCommonOpen
public import ANNS.ChapterIII.LocalBlowFiniteChoice
public import ANNS.ChapterIII.SamuelNearUniform

/-! # III.2.72. From finite tests of final maps to a global log modification -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened
variable {R : LocRingSpC} {W : Set R.space} {ι : Type}

namespace FiniteTests

open Marked.CompactPart

/-- Finite log resolution on a chart, with no bound on its length specified. -/
def Good (D : Chart (singular R)) : Prop :=
  LogResolution (singularIdeal D.base) D.proj

theorem chart_of_log {T G : LocRingSpC} (i : T ⟶ R)
    [hi : LocallyRingedSpace.IsOpenImmersion i.val] {π : G ⟶ T}
    (b : LogResolution (singularIdeal T) π) :
    Over π (i.val.base ⁻¹' singular R) := by
  rw [SingularLocus.preimage_open,← singular_support b.proper.target]
  exact b.proper

/-- Cut down a finite test to precisely the requested open. -/
theorem cut {D : Chart (singular R)} (d : Good D) (U : Opens R.space)
    (h : U ≤ D.region) :
    ∃ C : Chart (singular R), Good C ∧ C.region = U ∧ C.Included D := by
  let i := inclusion R U
  obtain ⟨j,hj,e⟩ := sub_open i D.incl ((OpenLift.incl_range R U).le.trans h)
  obtain ⟨G,π,b,⟨q⟩⟩ := OpenRestriction.log j (show LogResolution _ _ from d)
  rw [singular_ideal_pull] at b
  let C : Chart (singular R) := ⟨_,G,i,π,inferInstance,chart_of_log i b⟩
  refine ⟨C,b,SetLike.ext' (OpenLift.incl_range R U),q.lift,q.immersion,?_,?_⟩
  · change q.lift ≫ D.proj ≫ D.incl = π ≫ i
    rw [← Category.assoc,q.comm,Category.assoc,e]
  rw [q.full]
  ext x
  change D.proj.val.base x ∈ range j.val.base ↔
    D.incl.val.base (D.proj.val.base x) ∈ range i.val.base
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(map_comp _ _ e z).symm.trans (congrArg D.incl.val.base hz)⟩
  rintro ⟨z,hz⟩
  exact ⟨z,(embedding D.incl).injective ((map_comp _ _ e z).trans hz)⟩

/-- Even for a non-compact open it suffices to bound the closure of
its singular part in the ambient space. -/
theorem on_region (h : IsComplexSpace R) (hr : Reduced R) (U : Opens R.space)
    (k : IsCompact (closure ((U : Set R.space) ∩ singular R))) :
    ∃ D : Chart (singular R), Good D ∧ D.region = U := by
  let i := inclusion R U
  obtain ⟨G,π,b⟩ := log_open h hr i (by
    rw [← SingularLocus.preimage_open i,image_preimage_eq_range_inter]
    change IsCompact (closure (range (inclusion R U).val.base ∩ singular R))
    rwa [OpenLift.incl_range])
  exact ⟨⟨_,G,i,π,inferInstance,chart_of_log i b⟩,b,SetLike.ext' (OpenLift.incl_range R U)⟩

/-- A common finite log resolution realizing prescribed full restrictions
on any finite subfamily. There are no maps between these witnesses. -/
def Joint (F : ι → Chart (singular R)) : Prop :=
  ∀ J : Finset ι, ∃ D : Chart (singular R), Good D ∧ ∀ i ∈ J, (F i).Included D

theorem Joint.exact_regions {F : ι → Chart (singular R)} (t : Joint F) (J : Finset ι) :
    ∃ D : Chart (singular R), Good D ∧
      (∀ x : R.space, x ∈ D.region ↔ ∃ i ∈ J, x ∈ (F i).region) ∧
      ∀ i ∈ J, (F i).Included D := by
  obtain ⟨B,b,f⟩ := t J
  let U : Opens R.space := ⟨⋃ i ∈ J, ((F i).region : Set R.space),
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (F i).region.isOpen⟩
  have m (x : R.space) : x ∈ U ↔ ∃ i ∈ J, x ∈ (F i).region := by
    change x ∈ (⋃ i ∈ J, ((F i).region : Set R.space)) ↔ _
    simp only [mem_iUnion,SetLike.mem_coe,exists_prop]
  have u : U ≤ B.region := by
    intro x hx
    obtain ⟨i,hi,p⟩ := (m x).mp hx
    exact (f i hi).region p
  obtain ⟨D,d,e,v⟩ := cut b U u
  refine ⟨D,d,by rw [e]; exact m,fun i hi => (f i hi).of_region v ?_⟩
  rw [e]
  exact fun x hx => (m x).mpr ⟨i,hi,hx⟩

/-- Full inclusions are automatic on the finite unions. Comparing
intermediate centers or choosing any transition data is unnecessary. -/
theorem Joint.directed {F : ι → Chart (singular R)} (t : Joint F) (c : Covers F) :
    ∃ P : Finset ι → Chart (singular R), Compatible P ∧ Covers P ∧
      (∀ J, Good (P J)) ∧ (∀ J, ∀ i ∈ J, (F i).Included (P J)) := by
  choose P hp hU inc using t.exact_regions
  have mono (J K : Finset ι) (s : J ⊆ K) : (P J).Included (P K) := by
    apply Chart.included_of_common
    intro x hx
    obtain ⟨i,hi,p⟩ := (hU J x).mp hx
    exact ⟨F i,p,inc J i hi,inc K i (s hi)⟩
  refine ⟨P,fun J K => ⟨J ∪ K,mono _ _ Finset.subset_union_left,
    mono _ _ Finset.subset_union_right⟩,?_,hp,inc⟩
  intro x
  obtain ⟨i,p⟩ := c x
  exact ⟨{i},(hU _ x).mpr ⟨i,Finset.mem_singleton_self i,p⟩⟩

/-- Pointwise finite alternatives. The input checks only finite batches
and need not select compatible options, even on pairs of batches. -/
theorem resolve (h : IsComplexSpace R) (hr : Reduced R)
    (options : ι → Set (Chart (singular R))) (fin : ∀ i, (options i).Finite)
    (cover : ∀ x : R.space, ∃ i, ∀ C ∈ options i, x ∈ C.region)
    (test : ∀ J : Finset ι, ∃ D : Chart (singular R), Good D ∧
      ∀ i ∈ J, ∃ C ∈ options i, C.Included D) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π ∧ ∃ F : ι → Chart (singular R),
        (∀ i, F i ∈ options i) ∧ Covers F ∧ Restricts π F := by
  obtain ⟨F,hF,t⟩ := finite_selection options Chart.Included Good fin test
  have c : Covers F := by
    intro x
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,hi _ (hF i)⟩
  obtain ⟨P,a,u,b,v⟩ := Joint.directed t c
  obtain ⟨G,π,g,d,r⟩ := a.log_singular h hr u b
  refine ⟨G,π,g,d,F,hF,c,fun i => ?_⟩
  obtain ⟨q⟩ := r {i}
  have := q.immersion
  obtain ⟨j,hj,e,s⟩ := v {i} i (Finset.mem_singleton_self i)
  refine ⟨⟨j ≫ q.lift,comp_open _ _,?_,?_⟩⟩
  · rw [Category.assoc,q.comm]
    exact e
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change π.val.base (q.lift.val.base (j.val.base y)) ∈ (F i).region
    rw [q.point]
    exact s.le ⟨y,rfl⟩
  intro hx
  have z := (v {i} i (Finset.mem_singleton_self i)).region hx
  obtain ⟨y,rfl⟩ := q.above (x := x) z
  obtain ⟨p,rfl⟩ := s.ge (show (P {i}).map.val.base y ∈ (F i).region by
    rw [Chart.map,← q.comm]; exact hx)
  exact ⟨p,rfl⟩

end FiniteTests
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
