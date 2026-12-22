module

public import ANNS.ChapterIII.LocalBlowCenterComparison
public import ANNS.ChapterIII.CurveResolveStalk

/-! # III.2.72. Centers invisible to the comparison of final log maps -/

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

open IsLocalRing Dimension

/-- In a local domain a factor of a nonzero principal ideal is principal. -/
theorem factor_principal {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
    {I : Ideal O} {a : O} (ha : a ≠ 0) (d : I ∣ Ideal.span {a}) : I.IsPrincipal := by
  obtain ⟨J,e⟩ := d
  have p : ∃ x ∈ I, ∃ y ∈ J, ∃ r, x*y = a*r ∧ IsUnit r := by
    by_contra t
    have s : I*J ≤ Ideal.span {a} * maximalIdeal O := by
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨r,l⟩ := Ideal.mem_span_singleton.mp (e.ge (Ideal.mul_mem_mul hx hy))
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨r,fun hr => t ⟨x,hx,y,hy,r,l,hr⟩,l.symm⟩
    obtain ⟨z,hz,l⟩ := Ideal.mem_span_singleton_mul.mp
      (s (e.le (Ideal.subset_span (mem_singleton _))))
    have m : z = 1 := mul_left_cancel₀ ha (l.trans (mul_one a).symm)
    exact hz (m.symm ▸ isUnit_one)
  obtain ⟨x,hx,y,hy,r,l,hr⟩ := p
  have yn : y ≠ 0 := right_ne_zero_of_mul (l.symm ▸ mul_ne_zero ha hr.ne_zero)
  refine ⟨⟨x,le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr hx))⟩⟩
  intro z hz
  have b : a ∣ z*y := Ideal.mem_span_singleton.mp (e.ge (Ideal.mul_mem_mul hz hy))
  apply Ideal.mem_span_singleton.mpr
  apply (mul_dvd_mul_iff_right yn).mp
  rw [l]
  exact dvd_trans (by simpa only [mul_one] using mul_dvd_mul_left a (show r ∣ 1 from hr.dvd)) b

variable {C D : Chart (singular B)} {y : C.top.space} {Z : Set R.space}

theorem NonprincipalAt.high (h : IsComplexManifold N) (p : NonprincipalAt i Z f x) :
    1 < localDim N x := by
  obtain ⟨L,j,z,v,hj,e,_,bad⟩ := p
  apply lt_of_not_ge
  intro b
  rw [← e,Dimension.open_eq j] at b
  have a := manifold j h
  let _ := (example_2_31_i a).noetherian z
  have k := CurveNormalization.smooth_normal (R := L) (x := z) (a.chart z)
  let _ := k.1
  let _ := k.2
  let _ := Curve.dedekind (LocalRing L z) b
  exact bad inferInstance

/-- This is ideal divisibility, not set-theoretic containment. It is
tested downstairs, before taking the partial lift into account. -/
def ExceptionalCenter (i : R ⟶ B) (Z : Set R.space) (b : B.space) : Prop :=
  ∃ z ∈ Z, i.val.base z = b ∧ ∀ m : ℕ, ¬ (vanishing R Z).atPoint z ∣
    ((extendIdeal i (singularIdeal B)).atPoint z)^m

theorem NonprincipalAt.exceptional (a : Good C) (k : AnalyticSubset R Z)
    (p : NonprincipalAt i Z C.map y) : ExceptionalCenter i Z (C.map.val.base y) := by
  obtain ⟨L,j,z,v,hj,e,l,bad⟩ := p
  have mem : v.val.base z ∈ Z := by
    by_contra r
    apply bad
    apply principal_extended
    rw [(vanishing R Z).off_support (by rwa [support_vanishing k])]
    exact ⟨⟨1,Ideal.span_singleton_one.symm⟩⟩
  refine ⟨v.val.base z,mem,(map_comp _ _ l z).trans (congrArg C.map.val.base e),?_⟩
  rintro m ⟨J,t⟩
  have dvd : (extendIdeal v (vanishing R Z)).atPoint z ∣
      ((extendIdeal (v ≫ i) (singularIdeal B)).atPoint z)^m := by
    refine ⟨Ideal.map (sharp v z) J,?_⟩
    rw [extend_comp,extended_stalk,← Ideal.map_pow,t,Ideal.map_mul,extended_stalk]
  have u : Modules.Invertible (extendIdeal (v ≫ i) (singularIdeal B)).asModule := by
    rw [l,extend_comp,Chart.map,extend_comp,singular_ideal_pull]
    exact invertible_pull j a.principal.invertible
  obtain ⟨r,hr,g⟩ := (LocallyPrincipal.of_invertible u).germs z
  rw [g,Ideal.span_singleton_pow] at dvd
  have := ((corollary_2_5 (manifold j a.smooth)).2 z).2.1
  exact bad (factor_principal (pow_ne_zero m (nonZeroDivisors.ne_zero hr)) dvd)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
