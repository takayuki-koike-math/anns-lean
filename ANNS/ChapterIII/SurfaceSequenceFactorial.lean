module

public import ANNS.ChapterIII.SurfaceSequenceHeight

/-! # ANNS III.2.71–72. Removing all common curve factors by Noetherian induction -/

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
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}
variable {π : T ⟶ R} {ρ : S ⟶ T} {y : T.space}

theorem residual_strict [IsNoetherianRing A] {a : A} (ha : ¬ IsUnit a)
    (hq : Q ≠ ⊥) (hl : Q ≤ Ideal.span {a}) : Q < residual Q a := by
  have he := split_factor hl
  apply lt_of_le_not_ge (he.le.trans Ideal.mul_le_right)
  intro hn
  have hi : ∀ n : ℕ, Q ≤ Ideal.span {a} ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      exact he.le.trans (Ideal.mul_mono le_rfl (hn.trans ih))
  exact hq (bot_unique ((le_iInf hi).trans
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.span_singleton_ne_top ha)).le))

theorem Bound.factor {a : A} (h : Bound (residual Q a) n) (hl : Q ≤ Ideal.span {a}) :
    Bound Q n := by
  obtain ⟨b,D,he,hd,hb⟩ := h
  refine ⟨a*b,D,?_,hd,hb⟩
  exact (split_factor hl).trans (by rw [he,← mul_assoc,Ideal.span_singleton_mul_span_singleton])

/-- Every ideal in a Noetherian factorial local domain of dimension at most
two is a principal factor times an ideal of finite colength. -/
theorem factorial_bound [IsNoetherianRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (hd : ringKrullDim A ≤ 2) (Q : Ideal A) : ∃ n, Bound Q n := by
  refine IsNoetherian.induction (R := A) (M := A) (P := fun Q => ∃ n, Bound Q n) ?_ Q
  intro D ih
  by_cases he : D = ⊥
  · rw [he]
    exact ⟨0,Bound.of_principal (by infer_instance) _⟩
  by_cases hm : maximalIdeal A ≤ Ideal.radical D
  · exact ⟨_,of_radical hm⟩
  obtain ⟨p,hp,hl⟩ := has_prime_factor hd he hm
  obtain ⟨n,h⟩ := ih _ (residual_strict hp.not_isUnit he hl)
  exact ⟨n,h.factor hl⟩

theorem surface_bound (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    (Q : Ideal (LocalRing R x)) : ∃ n, Bound Q n := by
  obtain ⟨hn,hi,hf⟩ := (corollary_2_5 h).2 x
  apply factorial_bound _ Q
  have he := (Dimension.smooth_iff h.chart x).mpr hd
  rw [Dimension.formula_158] at he
  exact he.le

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
