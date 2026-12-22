module

public import ANNS.ChapterIII.CupNetChoice

/-! # Independence of lifted limiting configurations

An affine change of origin in Euclidean space acts linearly on lifted
paraboloid coordinates. For each nonzero coefficient, compactness gives
a uniform estimate over possible offsets between the original and the
perturbed vertex. Thus neither the offset nor the normal needs a limit.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open Set Function Filter
open scoped Classical Topology

namespace ANNS.ChapterIII.IntersectionCup.NetPacking
open Figure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι J : Type*} [Fintype J] {l : Filter ι} {δ : ℝ}

/-- Translation in the unlifted space, in homogeneous paraboloid coordinates. -/
def translateLift (b : E) : Ambient E →ₗ[ℝ] Ambient E where
  toFun q := (q.1, q.2.1 + q.1 • b,
    q.2.2 + inner ℝ q.2.1 b + inner ℝ b q.2.1 + q.1 * ‖b‖^2)
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add,Prod.snd_add,add_smul]
      abel
    · simp only [Prod.fst_add,Prod.snd_add,inner_add_left,inner_add_right]
      ring
  map_smul' a u := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul,
        RingHom.id_apply]
    · simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,
        real_inner_smul_right,smul_eq_mul,RingHom.id_apply]
      ring

theorem translateLift_lift (b z : E) : translateLift b (lift z) = lift (z + b) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change z + (1:ℝ) • b = z + b
    rw [one_smul]
  · change ‖z‖^2 + inner ℝ z b + inner ℝ b z + 1 * ‖b‖^2 = ‖z + b‖^2
    rw [← real_inner_self_eq_norm_sq (z + b),inner_add_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring

theorem translate_relation {c : J → ℝ} {u : J → E}
    (h : ∑ k, c k • lift (u k) = 0) (b : E) :
    ∑ k, c k • lift (u k + b) = 0 := by
  simpa only [map_sum,map_smul,translateLift_lift,map_zero] using congrArg (translateLift b) h

variable [FiniteDimensional ℝ E] {w : ι → J → E} {u : J → E}

/-- A vanishing relation remains small, uniformly over the possible
displacements of the selected vertex. -/
theorem eventually_small_relation (hu : ∀ k, Tendsto (fun i => w i k) l (𝓝 (u k)))
    {c : J → ℝ} (hc : ∑ k, c k • lift (u k) = 0) (j : J) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∀ b : E, ‖b‖ ≤ 1 →
      ‖∑ k, c k • lift (w i k + (b - w i j))‖ < r := by
  let R : (J → E) × E → Ambient E :=
    fun x => ∑ k, c k • lift (x.1 k + (x.2 - x.1 j))
  have hR : Continuous R := by
    unfold R lift
    fun_prop
  have hz : {u} ×ˢ Metric.closedBall (0 : E) 1 ⊆ {x | ‖R x‖ < r} := by
    rintro ⟨v,b⟩ ⟨hv,_⟩
    change v = u at hv
    subst v
    change ‖∑ k, c k • lift (u k + (b - u j))‖ < r
    rw [translate_relation hc,norm_zero]
    exact hr
  obtain ⟨U,V,ho,_,hU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_lt hR.norm continuous_const) hz
  have hw : Tendsto w l (𝓝 u) := tendsto_pi_nhds.mpr hu
  filter_upwards [hw.eventually (ho.mem_nhds (hU (mem_singleton u)))] with i hi
  intro b hb
  exact hUV (show (w i,b) ∈ U ×ˢ V from
    ⟨hi,hV (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)⟩)

variable [l.NeBot]

theorem linearIndependent_of_separation (hδ : 0 < δ)
    (hu : ∀ k, Tendsto (fun i => w i k) l (𝓝 (u k)))
    (hsep : ∀ T : Finset J, T.Nonempty → ∀ᶠ i in l,
      ∃ j ∈ T, ∃ b : E, ‖b‖ ≤ 1 ∧ ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧
        δ ≤ |L (lift b)| ∧ ∀ k ∈ T, k ≠ j → L (lift (w i k + (b - w i j))) = 0) :
    LinearIndependent ℝ (fun j => lift (u j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j₀
  by_contra hj₀
  let T := Finset.univ.filter fun j => c j ≠ 0
  have ht : T.Nonempty := ⟨j₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj₀⟩⟩
  have hs : ∀ᶠ i in l, ∀ j, c j ≠ 0 → ∀ b : E, ‖b‖ ≤ 1 →
      ‖∑ k, c k • lift (w i k + (b - w i j))‖ < |c j| * δ := by
    apply eventually_all.mpr
    intro j
    by_cases hj : c j = 0
    · exact Eventually.of_forall (fun _ h => (h hj).elim)
    exact (eventually_small_relation hu hc j (mul_pos (abs_pos.mpr hj) hδ)).mono
      (fun _ h _ => h)
  obtain ⟨i,hi,j,hj,b,hb,L,hL,hd,hvan⟩ := (hs.and (hsep T ht)).exists
  let z := ∑ k, c k • lift (w i k + (b - w i j))
  have he : L z = c j * L (lift b) := by
    unfold z
    rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [add_comm,sub_add_cancel,map_smul,smul_eq_mul]
    · intro k _ hkj
      by_cases hk : c k = 0
      · rw [hk,zero_smul,map_zero]
      rw [map_smul,hvan k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩) hkj,smul_zero]
  have hl := L.le_opNorm z
  rw [he,Real.norm_eq_abs,abs_mul,hL,one_mul] at hl
  exact (not_le_of_gt (hi j (Finset.mem_filter.mp hj).2 b hb))
    ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans hl)

/-- Lifted limits of any at most `p+2` nearby distinct labels from the
perturbed nets are linearly independent. The reference point `a i` can vary
arbitrarily with the index, as long as the normalized positions converge. -/
theorem linearIndependent_lift_limit {p : ℕ}
    {t : ι → ℝ} {P : ι → Finset E} {f : ι → E → E} {v : ι → J → E} {a : ι → E}
    (ht : ∀ᶠ i in l, 0 < t i) (hδ : 0 < δ)
    (hf : ∀ᶠ i in l, (∀ x ∈ P i, dist x (f i x) ≤ t i / 4) ∧
      ∀ Q : Finset E, Q ⊆ P i → Q.Nonempty → Q.card ≤ p+2 →
        (∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ 12 * t i) →
          ∃ x ∈ Q, ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧
            δ ≤ |L (lift ((t i)⁻¹ • (f i x - x)))| ∧
            ∀ y ∈ Q, y ≠ x → L (lift ((t i)⁻¹ • (f i y - x))) = 0)
    (hJ : Fintype.card J ≤ p+2)
    (hv : ∀ᶠ i in l, (∀ j, v i j ∈ P i) ∧ Injective (v i) ∧
      ∀ j k, dist (v i j) (v i k) ≤ 12 * t i)
    (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • (f i (v i j) - a i)) l (𝓝 (u j))) :
    LinearIndependent ℝ (fun j => lift (u j)) := by
  apply linearIndependent_of_separation
    (w := fun i j => (t i)⁻¹ • (f i (v i j) - a i)) hδ hu
  intro T hT
  filter_upwards [ht,hf,hv] with i hti hfi hvi
  let Q := T.image (v i)
  have hsub : Q ⊆ P i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hvi.1 j
  have hcard : Q.card ≤ p+2 :=
    Finset.card_image_le.trans ((Finset.card_le_univ T).trans hJ)
  have hdiam : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ 12 * t i := by
    intro x hx y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact hvi.2.2 j k
  obtain ⟨x,hx,L,hL,hd,hvan⟩ := hfi.2 Q hsub (hT.image _) hcard hdiam
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨j,hj,(t i)⁻¹ • (f i (v i j) - v i j),?_,L,hL,hd,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hti.le),← div_eq_inv_mul,
      div_le_iff₀ hti,one_mul,← dist_eq_norm,dist_comm]
    exact (hfi.1 _ (hvi.1 j)).trans (by linarith)
  · intro k hk hkj
    have he : f i (v i k) - a i + (f i (v i j) - v i j - (f i (v i j) - a i)) =
        f i (v i k) - v i j := by abel
    rw [← smul_sub,← smul_add,he]
    exact hvan _ (Finset.mem_image_of_mem _ hk) (fun e => hkj (hvi.2.1 e))

end ANNS.ChapterIII.IntersectionCup.NetPacking
