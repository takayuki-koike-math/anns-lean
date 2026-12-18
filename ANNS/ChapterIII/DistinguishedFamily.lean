module

public import ANNS.ChapterIII.RegularCoordinates
public import ANNS.ChapterIII.Preparation
public import Oka.RadicalDivision

/-! # ANNS III.2.43. Specializing a distinguished polynomial as an analytic family -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open Polynomial Weierstrass

theorem specialize (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    family c 0 = ((form c hc).map origin).map value := by
  rw [Polynomial.map_map,← form_map hc]
  rfl

theorem realize {P : Polynomial (HolGerm B)} (hP : Distinguished P m) :
    ∃ (c : Fin (P.natDegree+1) → B → ℂ), (∀ i, AnalyticAt ℂ (c i) 0) ∧
      (∀ x, c (Fin.last P.natDegree) x = 1) ∧
      (∀ y, polynomialFamily c (0,y) = 0 → y = 0) ∧
      (polynomialFamily c : Germ (𝓝 (0 : B × ℂ)) ℂ) = (polynomial P).val := by
  obtain ⟨c,hc,ht,he⟩ := form_lift hP.monic
  refine ⟨c,hc,ht,?_,?_⟩
  · intro y hy
    change (family c 0).eval y = 0 at hy
    rw [specialize hc,he,hP.center,eval_pow,eval_X] at hy
    exact eq_zero_of_pow_eq_zero hy
  have e := Oka.Cartan.family_zero_germ hc
  rw [he,germAt_zero_center] at e
  exact congrArg Subtype.val e

theorem prepare_linear {f : B × ℂ → ℂ} [FiniteDimensional ℂ B]
    (hf : AnalyticAt ℂ f 0) (hn : ¬ ∀ᶠ z in 𝓝 (0 : B × ℂ), f z = 0) :
    ∃ (L : (B × ℂ) ≃L[ℂ] (B × ℂ)) (j : ℕ) (c : Fin (j+1) → B → ℂ),
      (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ x, c (Fin.last j) x = 1) ∧
      (∀ y, polynomialFamily c (0,y) = 0 → y = 0) ∧
      ∀ᶠ z in 𝓝 (0 : B × ℂ), f (L z) = 0 ↔ polynomialFamily c z = 0 := by
  obtain ⟨L,N,hN⟩ := lemma_1_30 (f := ofFun f hf) (mt (germ_zero_iff hf).mp hn)
  obtain ⟨⟨u,P⟩,⟨hu,hp,he⟩,_⟩ := theorem_1_29 hN
  obtain ⟨c,hc,ht,h0,hg⟩ := realize hp
  have he' : (fun z ↦ f (L z)) =ᶠ[𝓝 0] fun z ↦ u.representative z * polynomialFamily c z := by
    apply Germ.coe_eq.mp
    change _ = (u.representative : Germ (𝓝 (0 : B × ℂ)) ℂ) *
      (polynomialFamily c : Germ (𝓝 (0 : B × ℂ)) ℂ)
    rw [hg,u.representative_germ]
    exact congrArg Subtype.val he
  have hnu : u.representative 0 ≠ 0 := by
    rw [← value_ofFun _ u.representative_analytic,ofFun_rep]
    exact (isUnit_iff_value_ne_zero _).mp hu
  refine ⟨L,_,c,hc,ht,h0,?_⟩
  filter_upwards [he',u.representative_analytic.continuousAt.eventually_ne hnu] with z hz hu'
  rw [hz,mul_eq_zero,or_iff_right hu']

end ANNS.ChapterIII.Parametrization
