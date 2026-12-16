module

public import Oka.Projection

/-! Oka II for germs in any finite dimension, with one family generating on a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem Vanish.transport (e : V ≃ W) (he : ∀ x, AnalyticAt ℂ e x)
    (hs : ∀ y, AnalyticAt ℂ e.symm y) (Z : Set W) (p : W)
    (h : Vanish (e ⁻¹' Z) (e.symm p)) : Vanish Z p := by
  obtain ⟨m, g, hg, hz, hgen⟩ := h
  have ht := (hs p).continuousAt.tendsto
  refine ⟨m, fun j x => g j (e.symm x), fun j => (hg j).comp (hs p), ?_, ?_⟩
  · filter_upwards [ht.eventually hz] with z hzz hmem
    exact hzz (by simpa using hmem)
  · filter_upwards [ht.eventually hgen] with q hq f hf hv
    have htt : Tendsto e (𝓝 (e.symm q)) (𝓝 q) := by
      simpa using (he (e.symm q)).continuousAt.tendsto
    obtain ⟨c, hc, heq⟩ := hq (fun x => f (e x))
      (hf.comp_of_eq (he _) (e.apply_symm_apply q)) (htt.eventually hv)
    refine ⟨fun j x => c j (e.symm x), fun j => (hc j).comp (hs q), ?_⟩
    filter_upwards [(hs q).continuousAt.tendsto.eventually heq] with z hz'
    simpa only [e.apply_symm_apply] using hz'

theorem AnalyticSetAt.pullback {Z : Set W} {p : V} (f : V → W)
    (hf : AnalyticAt ℂ f p) (h : AnalyticSetAt Z (f p)) :
    AnalyticSetAt (f ⁻¹' Z) p := by
  obtain ⟨n, g, hg, he⟩ := h
  exact ⟨n, fun i x => g i (f x), fun i => (hg i).comp hf, hf.continuousAt.tendsto.eventually he⟩

theorem OkaII.transport (L : V ≃L[ℂ] W) (h : OkaII V) : OkaII W := by
  intro Z p hz
  apply Vanish.transport L.toEquiv L.analyticAt L.symm.analyticAt
  apply h
  exact AnalyticSetAt.pullback L (L.analyticAt _) (by simpa using hz)

theorem product_origin [FiniteDimensional ℂ V] (ind : OkaII V)
    (Z : Set (V × ℂ)) (hZ : AnalyticSetAt Z 0) : Vanish Z 0 := by
  obtain ⟨n, f, hf, hz⟩ := hZ
  obtain ⟨L, hP⟩ := finite_preparation f hf
  let P (i : Fin n) : AnalyticUnitPolynomialFactor (fun z => f i (L z)) := Classical.choice (hP i)
  let Q (i : Fin n) := family (P i).coefficient
  have hQ (i) : AP (Q i) := AP.ofFn _ (P i).coefficient_analytic
  let T : Set (V × ℂ) := {z | ∀ i, (Q i z.1).eval z.2 = 0}
  have hT : Vanish T 0 := by
    by_cases h : ∃ k, ∀ x, (P k).coefficient (Fin.last (P k).degree) x = 1
    · obtain ⟨k,hk⟩ := h
      apply finite_projection ind (P k).coefficient (P k).coefficient_analytic hk Q hQ T
      exact fun _ => ⟨fun hx => ⟨hx k, hx⟩, fun hx => hx.2⟩
    · apply (Vanish.full 0).congr
      refine Eventually.of_forall (fun z => ⟨fun _ i => ?_, fun _ => mem_univ _⟩)
      have hi := ((P i).monic_or_zero.resolve_left (fun he => h ⟨i,he⟩)).2
      change polynomialFamily (P i).coefficient z = 0
      simp [polynomialFamily_eq_sum, hi]
  apply Vanish.transport L.toEquiv L.analyticAt L.symm.analyticAt
  change Vanish (L ⁻¹' Z) (L.symm 0)
  rw [map_zero]
  apply hT.congr
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have hu := Filter.eventually_all.mpr
    (fun i => (P i).unit_analytic.continuousAt.eventually_ne (P i).unit_nonzero)
  filter_upwards [ht.eventually hz, hu, Filter.eventually_all.mpr (fun i => (P i).factorization)]
    with z hzz huz hez
  rw [mem_preimage, hzz]
  exact forall_congr' (fun i => by
    rw [hez i, mul_eq_zero, or_iff_right (huz i)]
    rfl)

theorem OkaII.prod [FiniteDimensional ℂ V] (ind : OkaII V) : OkaII (V × ℂ) := by
  intro Z p hZ
  let e : (V × ℂ) ≃ (V × ℂ) := Equiv.addRight p
  have he (x) : AnalyticAt ℂ e x := analyticAt_id.add analyticAt_const
  have hs (x) : AnalyticAt ℂ e.symm x := analyticAt_id.add analyticAt_const
  apply Vanish.transport e he hs
  have h0 : e.symm p = 0 := add_neg_cancel p
  rw [h0]
  apply product_origin ind
  apply AnalyticSetAt.pullback e (he 0)
  simpa only [show e 0 = p from zero_add p] using hZ

/-- The vanishing ideal of any locally analytic subset is uniformly finitely generated.
This form quantifies over all nearby germs including those at points off the subset. -/
theorem okaII (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : OkaII V := by
  generalize hn : Module.finrank ℂ V = n
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    intro Z p _
    by_cases h : p ∈ Z
    · apply (Vanish.full p).congr
      exact Eventually.of_forall (fun z => ⟨fun _ => Subsingleton.elim p z ▸ h, fun _ => mem_univ _⟩)
    · apply (Vanish.empty p).congr
      exact Eventually.of_forall (fun z => by rw [Subsingleton.elim z p]; simp [h])
  | succ n ih =>
    let L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] V :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn, Module.finrank_prod])
    exact OkaII.transport L (OkaII.prod (ih (Fin n → ℂ) (by simp)))

end Oka.Second
