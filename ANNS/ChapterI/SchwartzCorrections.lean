module

public import ANNS.ChapterI.CompactPerturbationReduction
public import ANNS.ChapterI.LocallyConvexSeries
public import Mathlib.Data.Nat.Find

/-!
# Controlled corrections for ANNS I.6.56

We use contraction ratio 1/4 and geometric summation bound 1/2. A slowly
increasing choice of controlling neighborhood accommodates arbitrarily large
compact-lifting constants. This is the same compact-lift mechanism as (17)
in ANNS, without imposing a norm on the Fréchet source.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped Pointwise

namespace ANNS.CompactPerturbation

section Selection
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Choose the strongest currently affordable neighborhood, retaining every
weaker constraint. No uniform bound on the lifting constants is assumed. -/
theorem normalized_controlled_lift (T : E →ₗ[ℝ] F) (U : Set E)
    (D : Set F) (V : ℕ → Set E) (hmono : Antitone V) (hbal : ∀ j, Balanced ℝ (V j))
    (c : ℕ → ℕ) (hsmall : D ⊆ T '' ((1 / 4 : ℝ) • U))
    (hlift : ∀ j, D ⊆ T '' (((c j : ℝ) + 1) • V j ∩ (1 / 4 : ℝ) • U))
    (n : ℕ) {z : F} (hz : z ∈ D) :
    ∃ u : E, T u = z ∧ u ∈ (1 / 4 : ℝ) • U ∧
      ∀ j ≤ n, (c j : ℝ) + 1 ≤ (2 : ℝ) ^ n → u ∈ (2 : ℝ) ^ n • V j := by
  classical
  by_cases h : ∃ j ≤ n, (c j : ℝ) + 1 ≤ (2 : ℝ) ^ n
  · obtain ⟨j, hjn, hj⟩ := h
    let i := Nat.findGreatest (fun k ↦ (c k : ℝ) + 1 ≤ (2 : ℝ) ^ n) n
    have hi : (c i : ℝ) + 1 ≤ (2 : ℝ) ^ n :=
      Nat.findGreatest_spec (P := fun k ↦ (c k : ℝ) + 1 ≤ (2 : ℝ) ^ n) hjn hj
    obtain ⟨u, ⟨huV, huU⟩, hTu⟩ := hlift i hz
    refine ⟨u, hTu, huU, ?_⟩
    intro k hkn hk
    have hki : k ≤ i :=
      Nat.le_findGreatest (P := fun k ↦ (c k : ℝ) + 1 ≤ (2 : ℝ) ^ n) hkn hk
    have hnorm : ‖(c i : ℝ) + 1‖ ≤ ‖(2 : ℝ) ^ n‖ := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact hi
    have hu : u ∈ (2 : ℝ) ^ n • V i := (hbal i).smul_mono hnorm huV
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, hmono hki hv, rfl⟩
  · obtain ⟨u, hu, hTu⟩ := hsmall hz
    exact ⟨u, hTu, hu, fun j hjn hj ↦ (h ⟨j, hjn, hj⟩).elim⟩

/-- Scaled corrections shrink the residual at rate 1/4, and satisfy all
currently affordable neighborhood bounds at rate 1/2. -/
theorem scaled_controlled_lift (T : E →ₗ[ℝ] F) (U : Set E) (D : Set F)
    (V : ℕ → Set E) (hmono : Antitone V) (hbal : ∀ j, Balanced ℝ (V j))
    (c : ℕ → ℕ) (hsmall : D ⊆ T '' ((1 / 4 : ℝ) • U))
    (hlift : ∀ j, D ⊆ T '' (((c j : ℝ) + 1) • V j ∩ (1 / 4 : ℝ) • U))
    (n : ℕ) {y : F} (hy : y ∈ (1 / 4 : ℝ) ^ n • D) :
    ∃ x : E, T x = y ∧ x ∈ (1 / 4 : ℝ) ^ (n + 1) • U ∧
      ∀ j ≤ n, (c j : ℝ) + 1 ≤ (2 : ℝ) ^ n → x ∈ (1 / 2 : ℝ) ^ n • V j := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨u, hTu, hu, hcontrol⟩ := normalized_controlled_lift T U D V hmono hbal c hsmall hlift n hz
  refine ⟨(1 / 4 : ℝ) ^ n • u, by rw [map_smul, hTu], ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, hv, by rw [pow_succ, smul_smul]⟩
  · intro j hjn hj
    obtain ⟨v, hv, huv⟩ := hcontrol j hjn hj
    refine ⟨v, hv, ?_⟩
    rw [← huv, smul_smul, ← mul_pow]
    norm_num

end Selection

section Convergence
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [CompleteSpace E] [FirstCountableTopology E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]

/-- The convergent correction-series step of Schwartz's theorem. A compact,
symmetric residual set fitting inside T(U/4) makes T+K surjective. -/
theorem surjective_of_small_compact (T K : E →L[ℝ] F) (ho : IsOpenMap T)
    (U : Set E) (hU0 : (0 : E) ∈ U) (hUo : IsOpen U)
    (D : Set F) (hD : IsCompact D) (hneg : ∀ y ∈ D, -y ∈ D)
    (hKU : K '' U ⊆ D) (hsmall : D ⊆ T '' ((1 / 4 : ℝ) • U)) : Surjective (T + K) := by
  classical
  obtain ⟨V, hVbasis, hV⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  have hVo (j : ℕ) : IsOpen (V j) := (hV j).1
  have hV0 (j : ℕ) : (0 : E) ∈ V j := mem_of_mem_nhds (hVbasis.mem j)
  have hVbal (j : ℕ) : Balanced ℝ (V j) := (hV j).2.1.1
  have hBo : IsOpen ((1 / 4 : ℝ) • U) :=
    (Homeomorph.smulOfNeZero (1 / 4 : ℝ) (by norm_num)).isOpenMap _ hUo
  have hlifts (j : ℕ) : ∃ c : ℕ,
      D ⊆ T '' (((c : ℝ) + 1) • V j ∩ (1 / 4 : ℝ) • U) :=
    compact_uniform_lifts T ho hD hBo hsmall (hVo j) (hV0 j) (hVbal j)
  choose c hc using hlifts
  let f := T + K
  have hImage : T '' U ⊆ Set.range f := by
    rintro y ⟨x0, hx0, hx0y⟩
    have hinit : y - f x0 ∈ (1 / 4 : ℝ) ^ 0 • D := by
      have heq : y - f x0 = -K x0 := by
        change y - (T x0 + K x0) = -K x0
        rw [hx0y]
        abel
      simpa only [heq, pow_zero, one_smul] using hneg _ (hKU ⟨x0, hx0, rfl⟩)
    have hstep (n : ℕ) (x : E) (hx : y - f x ∈ (1 / 4 : ℝ) ^ n • D) :
        ∃ z : E, y - f z ∈ (1 / 4 : ℝ) ^ (n + 1) • D ∧
          ∀ j ≤ n, (c j : ℝ) + 1 ≤ (2 : ℝ) ^ n →
            z - x ∈ (1 / 2 : ℝ) ^ n • V j := by
      obtain ⟨v, hTv, hvU, hv⟩ := scaled_controlled_lift T.toLinearMap U D V
        hVbasis.antitone hVbal c hsmall hc n hx
      have hres : y - f (x + v) = -K v := by
        change y - (T (x + v) + K (x + v)) = -K v
        rw [map_add, map_add]
        change T v = y - (T x + K x) at hTv
        rw [hTv]
        abel
      refine ⟨x + v, ?_, fun j hjn hj ↦ ?_⟩
      · rw [hres]
        obtain ⟨w, hw, rfl⟩ := hvU
        refine ⟨-K w, hneg _ (hKU ⟨w, hw, rfl⟩), ?_⟩
        change (1 / 4 : ℝ) ^ (n + 1) • (-K w) = -K ((1 / 4 : ℝ) ^ (n + 1) • w)
        rw [map_smul, smul_neg]
      · simpa only [add_sub_cancel_left] using hv j hjn hj
    let x : ∀ n, {z : E // y - f z ∈ (1 / 4 : ℝ) ^ n • D} := fun n ↦ Nat.recOn n
      ⟨x0, hinit⟩ (fun k xk ↦
        ⟨(hstep k xk.val xk.property).choose, (hstep k xk.val xk.property).choose_spec.1⟩)
    have hcontrol (n j : ℕ) (hjn : j ≤ n) (hj : (c j : ℝ) + 1 ≤ (2 : ℝ) ^ n) :
        (x (n + 1)).val - (x n).val ∈ (1 / 2 : ℝ) ^ n • V j :=
      (hstep n (x n).val (x n).property).choose_spec.2 j hjn hj
    have hCauchy : CauchySeq (fun n ↦ (x n).val) := by
      apply LocallyConvexSeries.cauchySeq_of_eventual_half_control
      intro W hW _
      obtain ⟨j, hj⟩ := hVbasis.mem_iff.mp hW
      have hpow : ∀ᶠ n : ℕ in atTop, (c j : ℝ) + 1 ≤ (2 : ℝ) ^ n :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
          (eventually_ge_atTop ((c j : ℝ) + 1))
      filter_upwards [hpow, eventually_ge_atTop j] with n hpn hjn
      obtain ⟨v, hv, he⟩ := hcontrol n j hjn hpn
      exact ⟨v, hj hv, he⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hresidual : Tendsto (fun n ↦ y - f (x n).val) atTop (𝓝 (0 : F)) := by
      have hd : ∀ n, ∃ d ∈ D, (1 / 4 : ℝ) ^ n • d = y - f (x n).val := fun n ↦ (x n).property
      choose d hdD hdEq using hd
      have ht := (hD.isVonNBounded ℝ).smul_tendsto_zero (Eventually.of_forall hdD)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1))
      have heq : (fun n ↦ (1 / 4 : ℝ) ^ n • d n) = (fun n ↦ y - f (x n).val) := funext hdEq
      rwa [show ((fun n ↦ (1 / 4 : ℝ) ^ n) • d) =
        (fun n ↦ (1 / 4 : ℝ) ^ n • d n) from rfl, heq] at ht
    have heq : y - f z = 0 := tendsto_nhds_unique
      (((continuous_const.sub f.continuous).tendsto z).comp hz) hresidual
    exact ⟨z, (sub_eq_zero.mp heq).symm⟩
  apply LinearMap.range_eq_top.mp
  apply f.toLinearMap.range.eq_top_of_nonempty_interior'
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset ((ho U hUo).mem_nhds ⟨0, hU0, T.map_zero⟩) hImage

end Convergence
end ANNS.CompactPerturbation
