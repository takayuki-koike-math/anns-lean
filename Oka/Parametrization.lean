module

public import Oka.SmallProjection

/-! Local parametrization over a full base by repeated finite projections. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak

structure Dominant (π : V → B) (Z : Set V) (a : V) : Prop extends Small π Z a where
  onto : ∀ᶠ x in 𝓝 (0 : B), x ∈ π '' Z

variable {ρ : V → B × ℂ}
open Metric

theorem reduce_dimension [FiniteDimensional ℂ B] (h : Small ρ Z a)
    (hn : ¬ ∀ᶠ x in 𝓝 (0 : B × ℂ), x ∈ ρ '' Z) :
    ∃ (π : V → B) (T : Set V), Small π T a ∧ ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T := by
  obtain ⟨m,F,hF,he⟩ := local_image h.small h.center h.space h.hol
  have hi : ∃ i, ¬ ∀ᶠ w in 𝓝 (0 : B × ℂ), F i w = 0 := by
    by_contra! he'
    exact hn ((he.and (Filter.eventually_all.mpr he')).mono fun _ hz => hz.1.mpr hz.2)
  obtain ⟨i,hi⟩ := hi
  obtain ⟨δ,hδ,hs⟩ := eventually_nhds_iff_ball.mp (hF i).eventually_analyticAt
  obtain ⟨L,hL⟩ := exists_regular_direction isOpen_ball (mem_ball_self hδ) (F i) hs hi
  have hf : AnalyticAt ℂ (F i ∘ L) 0 := (hF i).comp_of_eq (L.analyticAt _) (map_zero _)
  obtain ⟨P⟩ := Preparation.exists_germPreparation (F i ∘ L) hf hL
  let c := fun k : Fin (P.degree+1) => fun x => P.coefficient x k
  have hc (k) : AnalyticAt ℂ (c k) 0 := P.coefficient_analytic _
  have ht (x) : c (Fin.last P.degree) x = 1 := P.leading_one _
  have h0 (y) (hy : polynomialFamily c (0,y) = 0) : y = 0 := by
    rw [polynomialFamily_eq_sum, Fin.sum_univ_castSucc, ht, one_mul, Fin.val_last] at hy
    have h' (j : Fin P.degree) : c j.castSucc 0 = 0 := P.lower_zero _ j.isLt
    simp only [h', zero_mul, Finset.sum_const_zero, zero_add] at hy
    exact eq_zero_of_pow_eq_zero hy
  have hr := h.rotate L
  have hu := hr.hol.continuousAt.tendsto
  have hv := h.hol.continuousAt.tendsto
  rw [hr.center] at hu
  rw [h.center] at hv
  have he' : ∀ᶠ z in 𝓝 a, z ∈ Z → (L.symm ∘ ρ) z ∈ hypersurface c := by
    filter_upwards [hu.eventually P.factorization,
      hu.eventually (P.unit_analytic.continuousAt.eventually_ne P.unit_nonzero),hv.eventually he]
      with z hz hU hZ hzZ
    have H : (F i ∘ L) ((L.symm ∘ ρ) z) = 0 := by
      simp only [Function.comp_apply,L.apply_symm_apply]
      exact hZ.mp ⟨z,hzZ,rfl⟩ i
    rw [hz,mul_eq_zero,or_iff_right hU,coefficientPolynomial_eval_sum,Finset.sum_range] at H
    change polynomialFamily c _ = 0
    rw [polynomialFamily_eq_sum]
    exact H
  exact ⟨_,_,hr.step ht hc h0 he',he'.mono fun _ hz => ⟨fun hz' => ⟨hz',hz hz'⟩,And.left⟩⟩

abbrev Space (n : ℕ) := Fin n → ℂ

theorem small_to_dominant {n : ℕ} {σ : V → Space n} (h : Small σ Z a) :
    ∃ (m : ℕ) (π : V → Space m) (T : Set V), Dominant π T a ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T := by
  induction n generalizing Z with
  | zero =>
    refine ⟨0,σ,Z,⟨h,Eventually.of_forall ?_⟩,Eventually.of_forall (fun _ => Iff.rfl)⟩
    exact fun _ => ⟨a,h.point,Subsingleton.elim _ _⟩
  | succ n ih =>
    by_cases hf : ∀ᶠ x in 𝓝 (0 : Space (n+1)), x ∈ σ '' Z
    · exact ⟨_,σ,Z,⟨h,hf⟩,Eventually.of_forall (fun _ => Iff.rfl)⟩
    let L : (Space n × ℂ) ≃L[ℂ] Space (n+1) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Space,Module.finrank_prod])
    have hn : ¬ ∀ᶠ x in 𝓝 (0 : Space n × ℂ), x ∈ (L.symm ∘ σ) '' Z := by
      intro hh
      apply hf
      have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
      filter_upwards [ht.eventually hh] with x hx
      obtain ⟨z,hz,he⟩ := hx
      exact ⟨z,hz,L.symm.injective he⟩
    obtain ⟨π,T,ht,he⟩ := reduce_dimension (h.rotate L) hn
    obtain ⟨m,ρ,W,hw,he'⟩ := ih ht
    exact ⟨_,ρ,W,hw,(he.and he').mono fun _ h' => h'.1.trans h'.2⟩

theorem parametrization (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) :
    ∃ (m : ℕ) (π : V → Space m) (T : Set V), Dominant π T a ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T := by
  let L : Space (Module.finrank ℂ V) ≃L[ℂ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Space])
  exact small_to_dominant ((small_start hZ ha).rotate L)

end Oka.Third
