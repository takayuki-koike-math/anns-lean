module

public import ANNS.ChapterIII.LocalBlowGlobal
public import ANNS.ChapterIII.OpenMapLift

/-! # III.2.72. Testing full restrictions on an arbitrary open cover of the base -/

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

namespace Chart

variable {A B C D : Chart W}

/-- Two full restrictions of the same map can be compared by their regions. -/
theorem Included.of_region (a : A.Included D) (b : B.Included D)
    (h : A.region ≤ B.region) : A.Included B := by
  obtain ⟨i,hi,e,s⟩ := a
  obtain ⟨j,hj,f,t⟩ := b
  obtain ⟨v,hv,g⟩ := sub_open i j (s.le.trans ((preimage_mono h).trans t.ge))
  have p : v ≫ B.map = A.map := by rw [← f,← Category.assoc,g,e]
  refine ⟨v,hv,p,?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change B.map.val.base (v.val.base y) ∈ A.region
    rw [map_comp _ _ p]
    exact A.inside y
  intro hx
  have w : D.map.val.base (j.val.base x) ∈ A.region := by rw [map_comp _ _ f]; exact hx
  obtain ⟨y,hy⟩ := s.ge w
  exact ⟨y,(embedding j).injective ((map_comp _ _ g y).trans hy)⟩

/-- For full restrictions, the comparison into a fixed target is forced
on each common subchart. -/
theorem Included.forced (a : A.Included C) (b : A.Included D)
    {v : C.top ⟶ D.top} (e : v ≫ D.map = C.map) :
    ∃ i : A.top ⟶ C.top, LocallyRingedSpace.IsOpenImmersion i.val ∧
      range i.val.base = C.map.val.base ⁻¹' (A.region : Set R.space) ∧
      LocallyRingedSpace.IsOpenImmersion (i ≫ v).val ∧
      range (i ≫ v).val.base = D.map.val.base ⁻¹' (A.region : Set R.space) := by
  obtain ⟨i,hi,p,s⟩ := a
  obtain ⟨j,hj,q,t⟩ := b
  have m : i ≫ v = j := by
    apply D.unique A.proper.source A.proper.sourceReduced
    · rw [q]
      exact A.dense
    rw [Category.assoc,e,p,q]
  exact ⟨i,hi,s,m.symm ▸ hj,by rw [m,t]⟩

/-- Existence of common full subcharts point by point suffices. No transitions
between the subcharts are given, nor is this cover assumed directed. -/
theorem included_of_common
    (h : ∀ x ∈ C.region, ∃ A : Chart W, x ∈ A.region ∧ A.Included C ∧ A.Included D) :
    C.Included D := by
  let P := fun {S : LocRingSpC} (i : S ⟶ C.top) (j : S ⟶ D.top) =>
    j ≫ D.map = i ≫ C.map
  have res : ∀ {S L : LocRingSpC} (i : S ⟶ C.top) (j : S ⟶ D.top) (u : L ⟶ S),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion u.val →
      P i j → P (u ≫ i) (u ≫ j) := by
    intro S L i j u _ _ p
    unfold P at *
    rw [Category.assoc,p,Category.assoc]
  have uniq : ∀ {S : LocRingSpC} (i : S ⟶ C.top) (u v : S ⟶ D.top),
      LocallyRingedSpace.IsOpenImmersion i.val → P i u → P i v → u = v := by
    intro S i u v hi a b
    apply D.unique (space_out i C.proper.source)
      (ReducedFunctions.reduced_open i C.proper.sourceReduced) _ (a.trans b.symm)
    unfold P at b
    rw [b]
    exact C.dense.preimage hi.base_open.isOpenMap
  have loc : ∀ x : C.top.space, ∃ (S : LocRingSpC) (i : S ⟶ C.top) (j : S ⟶ D.top),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧ P i j := by
    intro x
    obtain ⟨A,hx,⟨i,hi,p,s⟩,⟨j,_,q,_⟩⟩ := h _ (C.inside x)
    exact ⟨_,i,j,hi,s.ge hx,q.trans p.symm⟩
  obtain ⟨v,hv⟩ := StrictBlowup.Descent.assemble P res uniq loc
  have e : v ≫ D.map = C.map := by
    apply StrictBlowup.Descent.hom_ext
    intro x
    obtain ⟨S,i,hi,hx,p⟩ := hv x
    exact ⟨S,i,hi,hx,(Category.assoc _ _ _).symm.trans p⟩
  have inj : Function.Injective v.val.base := by
    intro x y p
    obtain ⟨A,hx,a,b⟩ := h _ (C.inside x)
    obtain ⟨i,hi,s,m,_⟩ := a.forced b e
    have hy : C.map.val.base y ∈ A.region := by
      rw [← map_comp _ _ e,← p,map_comp _ _ e]
      exact hx
    obtain ⟨r,rfl⟩ := s.ge hx
    obtain ⟨t,rfl⟩ := s.ge hy
    exact congrArg i.val.base ((embedding (i ≫ v)).injective p)
  refine ⟨v,immersion_of_local v inj ?_,e,?_⟩
  · intro x
    obtain ⟨A,hx,a,b⟩ := h _ (C.inside x)
    obtain ⟨i,hi,s,m,_⟩ := a.forced b e
    exact ⟨_,i,hi,s.ge hx,m⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change D.map.val.base (v.val.base x) ∈ C.region
    rw [map_comp _ _ e]
    exact C.inside x
  intro hy
  obtain ⟨A,hx,a,b⟩ := h (D.map.val.base y) hy
  obtain ⟨i,_,_,_,s⟩ := a.forced b e
  obtain ⟨x,hx⟩ := s.ge hx
  exact ⟨i.val.base x,hx⟩

end Chart
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
