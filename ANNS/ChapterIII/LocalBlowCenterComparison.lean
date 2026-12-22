module

public import ANNS.ChapterIII.LocalBlowCenterTest

/-! # III.2.72. An exact pointwise comparison by principal pullbacks -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened
variable {R T N B P : LocRingSpC} {n : ℕ} {A : Set B.space} {W : Set R.space}
  {π : T ⟶ R} {i : R ⟶ B} {f : N ⟶ B} {x : N.space}

theorem lift_to_open [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (p : f.val.base x ∈ range i.val.base) : LocalLift i f x := by
  let U : Opens N.space := ⟨f.val.base ⁻¹' range i.val.base,
    hi.base_open.isOpen_range.preimage f.val.base.hom.continuous⟩
  let j := inclusion N U
  have a : range (j ≫ f).val.base ⊆ range i.val.base := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  exact ⟨_,j,OpenLift.factor i (j ≫ f) a,OpenLift.incl_open _ _,⟨⟨x,p⟩,rfl⟩,
    OpenLift.factor_comp i _ a⟩

/-- Any lift through the full sequence would make the same stalk principal.
Use the common dense open to identify partial lifts on an overlap. -/
theorem CenterFailure.no_lift [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (c : CenterFailure i π (i.val.base ⁻¹' A) n f x)
    (b : Over π (i.val.base ⁻¹' A)) (h : IsComplexSpace N) (hr : Reduced N)
    (d : Dense (f.val.base ⁻¹' Aᶜ)) : ¬ LocalLift (π ≫ i) f x := by
  obtain ⟨P,Q,σ,β,τ,Z,k,r,_,s,g,_,_,e,L,j,y,v,hj,hy,w,t⟩ := c
  rintro ⟨M,m,u,hm,⟨z,hz⟩,l⟩
  obtain ⟨S,a,b',q,ha,hb,eq,ay,_⟩ := overlap_point j m (hy.trans hz.symm)
  let E : Chart A := ⟨_,_,i,σ,hi,s.over b.analytic b.downstairs⟩
  let u' := b' ≫ u ≫ τ
  have aa := comp_open a j
  have v₁ : (a ≫ v) ≫ E.map = (a ≫ j) ≫ f := by
    change (a ≫ v) ≫ σ ≫ i = _
    rw [Category.assoc,w,Category.assoc]
  have v₂ : (u' ≫ β) ≫ E.map = (a ≫ j) ≫ f := by
    change ((b' ≫ u ≫ τ) ≫ β) ≫ σ ≫ i = _
    rw [eq]
    rw [← e] at l
    simp only [Category.assoc] at l ⊢
    rw [l]
  have iden : a ≫ v = u' ≫ β := by
    apply E.unique (space_out (a ≫ j) h) (ReducedFunctions.reduced_open (a ≫ j) hr)
      _ (v₁.trans v₂.symm)
    rw [v₂]
    exact dense_open (a ≫ j) d
  apply t
  rw [← ay,← principal_open a q,← extend_comp,iden,extend_comp]
  apply principal_extended
  obtain ⟨r,_,p⟩ := (LocallyPrincipal.of_invertible
    (StrictBlowup.RegularCenter.universal g).invertible).germs (u'.val.base q)
  exact ⟨⟨r,p⟩⟩

variable {C D : Chart (singular R)}

/-- A concrete obstruction at the given point, valid for each available
length of the target factorization. -/
theorem no_lift_iff_center (a : Good C) {y : C.top.space} (p : C.map.val.base y ∈ D.region)
    (s : Steps D.proj (D.incl.val.base ⁻¹' singular R) n) :
    ¬ LocalLift D.map C.map y ↔
      CenterFailure D.incl D.proj (D.incl.val.base ⁻¹' singular R) n C.map y := by
  refine ⟨fun e => center_failure s a.smooth C.dense (Subset.refl _) (lift_to_open p) e,
    fun c => c.no_lift D.proper C.proper.source C.proper.sourceReduced C.dense⟩

/-- No choice of a matching order, or even a length, for the source. -/
def CentersPass (C D : Chart (singular R)) : Prop :=
  ∀ y : C.top.space, C.map.val.base y ∈ D.region → C.map.val.base y ∈ singular R →
    ∀ n, ¬ CenterFailure D.incl D.proj (D.incl.val.base ⁻¹' singular R) n C.map y

theorem lifts_iff_centers (a : Good C) (b : Good D) : Lifts C D ↔ CentersPass C D := by
  constructor
  · exact fun l y p h _ t => t.no_lift D.proper C.proper.source
      C.proper.sourceReduced C.dense (l y p h)
  intro u y p h
  obtain ⟨m,t⟩ := b.steps
  rw [singular_support b.proper.target,← SingularLocus.preimage_open D.incl] at t
  exact by_contra fun e => u y p h m ((no_lift_iff_center a p t).mp e)

theorem included_iff_centers (a : Good C) (b : Good D) :
    C.Included D ↔ C.region ≤ D.region ∧ CentersPass C D ∧ CentersPass D C := by
  rw [included_iff_lifts a b,lifts_iff_centers a b,lifts_iff_centers b a]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
