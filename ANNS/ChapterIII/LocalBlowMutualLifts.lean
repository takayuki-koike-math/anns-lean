module

public import ANNS.ChapterIII.LocalBlowFiniteObstruction

/-! # III.2.72. Detecting full restriction of final maps by local lifts
in the two directions over singular points only. -/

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

open StrictBlowup.Descent Cartier Cartier.Pullback

namespace FiniteTests
variable {C D E : Chart (singular R)}

/-- No openness, invertibility, compatibility or uniqueness of the lifting
morphisms is required. Their domains are neighborhoods upstairs. -/
def Lifts (C D : Chart (singular R)) : Prop :=
  ∀ x : C.top.space, C.map.val.base x ∈ D.region →
    C.map.val.base x ∈ singular R → LocalLift D.map C.map x

theorem global_lift (a : Good C) (b : Good D) (r : C.region ≤ D.region)
    (p : Lifts C D) : ∃! v : C.top ⟶ D.top, v ≫ D.map = C.map := by
  obtain ⟨j,hj,e⟩ := sub_open C.incl D.incl r
  have eq : (C.proj ≫ j) ≫ D.incl = C.map := by rw [Category.assoc,e]; rfl
  have inv : Modules.Invertible
      (extendIdeal (C.proj ≫ j) (singularIdeal D.base)).asModule := by
    rw [extend_comp,singular_ideal_pull]
    exact a.principal.invertible
  have loc (x : C.top.space) : LocalLift D.proj (C.proj ≫ j) x := by
    by_cases h : (C.proj ≫ j).val.base x ∈ (singularIdeal D.base).support
    · rw [singular_support b.proper.target,← SingularLocus.preimage_open D.incl] at h
      have hx : C.map.val.base x ∈ singular R := by rw [← eq]; exact h
      obtain ⟨S,i,v,hi,u,k⟩ := p x (r (C.inside x)) hx
      have := OpenLift.mono D.incl
      refine ⟨S,i,v,hi,u,(cancel_mono D.incl).mp ?_⟩
      rw [Category.assoc,Category.assoc i,eq]
      exact k
    exact local_off b.proper _ _ h
  obtain ⟨v,hv,_⟩ := lift_global b.proper _ C.proper.source inv loc
  have m : v ≫ D.map = C.map := by rw [Chart.map,← Category.assoc,hv,eq]
  refine ⟨v,m,fun w hw => D.unique C.proper.source C.proper.sourceReduced ?_ (hw.trans m.symm)⟩
  rw [m]
  exact C.dense

theorem same_region (a : Good C) (b : Good D) (r : C.region = D.region)
    (p : Lifts C D) (q : Lifts D C) : C.Included D := by
  obtain ⟨v,e,u⟩ := global_lift a b r.le p
  obtain ⟨w,g,_⟩ := global_lift b a r.ge q
  have vw : v ≫ w = 𝟙 C.top := by
    apply C.unique C.proper.source C.proper.sourceReduced
    · rw [Category.id_comp]
      exact C.dense
    rw [Category.assoc,g,e,Category.id_comp]
  have wv : w ≫ v = 𝟙 D.top := by
    apply D.unique D.proper.source D.proper.sourceReduced
    · rw [Category.id_comp]
      exact D.dense
    rw [Category.assoc,e,g,Category.id_comp]
  let i : C.top ≅ D.top := ⟨v,w,vw,wv⟩
  refine ⟨v,iso_open i,e,?_⟩
  ext y
  constructor
  · intro _
    rw [r]
    exact D.inside y
  exact fun _ => ⟨w.val.base y,map_comp _ _ wv y⟩

/-- If the target is restricted, lift to that restriction. -/
theorem restrict_target (t : E.Included D) (r : C.region ≤ E.region)
    (p : Lifts C D) : Lifts C E := by
  intro x hx h
  obtain ⟨S,i,v,hi,hy,e⟩ := p x (t.region hx) h
  obtain ⟨j,hj,f,s⟩ := t
  have m : range v.val.base ⊆ range j.val.base := by
    rintro _ ⟨z,rfl⟩
    apply s.ge
    change D.map.val.base (v.val.base z) ∈ E.region
    rw [map_comp _ _ e]
    exact r (C.inside (i.val.base z))
  refine ⟨S,i,OpenLift.factor j v m,hi,hy,?_⟩
  rw [← f,← Category.assoc,OpenLift.factor_comp,e]

theorem restrict_source (t : E.Included D) (p : Lifts D C) : Lifts E C := by
  intro x hx h
  obtain ⟨j,hj,f,_⟩ := t
  rw [← f] at hx h
  obtain ⟨S,i,v,hi,⟨y,hy⟩,e⟩ := p (j.val.base x) hx h
  obtain ⟨B,m,n,z,hm,hn,k,hz,_⟩ := overlap_point j i hy.symm
  refine ⟨B,m,n ≫ v,hm,⟨z,hz⟩,?_⟩
  rw [Category.assoc,e,← Category.assoc,← k,Category.assoc,f]

/-- The backward lift at a point of D is required only above C's region.
The comparison on full inverse images and the inverse identities follow. -/
theorem included_iff_lifts (a : Good C) (b : Good D) :
    C.Included D ↔ C.region ≤ D.region ∧ Lifts C D ∧ Lifts D C := by
  constructor
  · intro h
    obtain ⟨j,hj,f,s⟩ := h
    refine ⟨?_,?_,?_⟩
    · exact Chart.Included.region (C := C) (D := D) ⟨j,hj,f,s⟩
    · intro x _ _
      exact ⟨_,𝟙 _,j,iso_open (Iso.refl _),⟨x,rfl⟩,by rw [Category.id_comp,f]⟩
    intro y hy _
    exact ⟨_,j,𝟙 _,hj,s.ge hy,by rw [Category.id_comp,f]⟩
  rintro ⟨r,p,q⟩
  obtain ⟨E,c,u,t⟩ := cut b C.region r
  exact (same_region a c u.symm (restrict_target t u.ge p) (restrict_source t q)).trans t

end FiniteTests
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
