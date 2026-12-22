module

public import ANNS.ChapterIII.CupSecantCollision

/-! # Collisions between two retracted simplices with matched sites

For each matched right vertex we transfer its entire coefficient to one
matching left vertex. This keeps both affine sums, removes duplicated
right vertices, and needs no uniqueness assumption on the matching.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology
open ANNS.SimplexCurrents

namespace ANNS.ChapterIII.IntersectionCup.Scaled
open SmoothRetract

variable {ι : Type} {l : Ultrafilter ι} {p : ℕ}

namespace PairWeights
variable {J : Type} [Fintype J] (m : J → J → Prop) (s t : J → ℝ)

def route (k : J) : J ⊕ J :=
  if h : ∃ j, m j k then Sum.inl h.choose else Sum.inr k

def transfer (q : J ⊕ J) : ℝ := ∑ k, if route m k = q then t k else 0

def coeff (q : J ⊕ J) : ℝ := Sum.elim s (fun _ => 0) q - transfer m t q

theorem right (k : J) :
    coeff m s t (.inr k) = if ∃ j, m j k then 0 else -(t k) := by
  have he (i : J) : route m i = Sum.inr k ↔ (¬∃ j, m j k) ∧ i = k := by
    unfold route
    split_ifs with h
    · constructor
      · intro e
        cases e
      · rintro ⟨hne,rfl⟩
        exact (hne h).elim
    · simp only [Sum.inr.injEq]
      exact ⟨fun e => ⟨e ▸ h,e⟩,And.right⟩
  simp only [coeff,Sum.elim_inr,zero_sub,transfer,he]
  by_cases h : ∃ j, m j k <;> simp [h]

theorem left (j : J) (hj : ∀ k, ¬m j k) : coeff m s t (.inl j) = s j := by
  have hn (k : J) : route m k ≠ Sum.inl j := by
    unfold route
    split_ifs with h
    · intro e
      exact hj k ((Sum.inl.inj e) ▸ h.choose_spec)
    · simp
  simp [coeff,transfer,hn]

theorem sum_coeff :
    ∑ q, coeff m s t q = (∑ j, s j) - ∑ k, t k := by
  unfold coeff transfer
  rw [Finset.sum_sub_distrib,Finset.sum_comm,Fintype.sum_sum_type]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_transfer (f : J ⊕ J → E) :
    ∑ q, transfer m t q • f q = ∑ k, t k • f (route m k) := by
  simp only [transfer,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [ite_smul]

theorem sum_weighted {v w : J → E} (hm : ∀ j k, m j k → v j = w k) :
    (∑ q, coeff m s t q • Sum.elim v w q) =
      (∑ j, s j • v j) - ∑ k, t k • w k := by
  have h (k : J) : Sum.elim v w (route m k) = w k := by
    unfold route
    split_ifs with he
    · exact hm _ _ he.choose_spec
    · rfl
  simp only [coeff,sub_smul,Finset.sum_sub_distrib,sum_transfer,h]
  rw [Fintype.sum_sum_type]
  simp

end PairWeights

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ι → E} {v w : ι → Fin (p+1) → E} {u z : Fin (p+1) → E} {t : ι → ℝ}
  {G : E → E} {x : E} {D : E →L[ℝ] E} {α β : ι → ModelSpace p}
variable {m : ι → Fin (p+1) → Fin (p+1) → Prop}

theorem pair_collision
    (ht : ∀ᶠ i in (l : Filter ι), 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) (l : Filter ι) (𝓝 (u j)))
    (hw : ∀ k, Tendsto (fun i => (t i)⁻¹ • (w i k - a i)) (l : Filter ι) (𝓝 (z k)))
    (hG : HasStrictFDerivAt G D x) (hfixu : ∀ j, D (u j) = u j)
    (hfixz : ∀ k, D (z k) = z k)
    (hy : Tendsto (fun i => blend (v i) (α i)) (l : Filter ι) (𝓝 x))
    (hy' : Tendsto (fun i => blend (w i) (β i)) (l : Filter ι) (𝓝 x))
    (he : ∀ᶠ i in (l : Filter ι), G (blend (v i) (α i)) = G (blend (w i) (β i)))
    (hα : ∀ᶠ i in (l : Filter ι), α i ∈ interior (simplex p))
    (hβ : ∀ᶠ i in (l : Filter ι), β i ∈ interior (simplex p))
    (hm : ∀ i j k, m i j k → v i j = w i k) (hn : ∀ i, ∃ k, ∀ j, ¬m i j k) :
    ∃ c d : Fin (p+1) → ℝ, (c ≠ 0 ∨ d ≠ 0) ∧ (∑ j, c j) = (∑ k, d k) ∧
      (∑ j, c j • u j) = (∑ k, d k • z k) ∧ (∀ k, 0 ≤ d k) ∧
      (∀ k, (∀ᶠ i in (l : Filter ι), ∃ j, m i j k) → d k = 0) ∧
      (∀ j, (∀ᶠ i in (l : Filter ι), ∀ k, ¬m i j k) → 0 ≤ c j) := by
  let V (i : ι) := Sum.elim (v i) (w i)
  let U := Sum.elim u z
  let C (i : ι) := PairWeights.coeff (m i) (barycentric p (α i)) (barycentric p (β i))
  have hlim : ∀ q, Tendsto (fun i => (t i)⁻¹ • (V i q - a i)) (l : Filter ι) (𝓝 (U q)) := by
    rintro (j|k)
    · exact hv j
    · exact hw k
  have hfix : ∀ q, D (U q) = U q := by
    rintro (j|k)
    · exact hfixu j
    · exact hfixz k
  have hc : ∀ᶠ i in (l : Filter ι), C i ≠ 0 ∧ ∑ q, C i q = 0 ∧
      blend (v i) (α i) - blend (w i) (β i) = ∑ q, C i q • V i q := by
    filter_upwards [hβ] with i hi
    refine ⟨?_,?_,(PairWeights.sum_weighted (m i) _ _ (hm i)).symm⟩
    · obtain ⟨k,hk⟩ := hn i
      intro e
      have heq := congrFun e (.inr k)
      have hne : ¬∃ j, m i j k := fun ⟨j,hj⟩ => hk j hj
      change PairWeights.coeff _ _ _ _ = (0:ℝ) at heq
      rw [PairWeights.right,ite_eq_right hne,neg_eq_zero] at heq
      exact (GeometricIteration.inside_pos hi k).ne' heq
    · simp only [C,PairWeights.sum_coeff,barycentric_sum,sub_self]
  obtain ⟨e,he',hs,hu,hq⟩ := collision_signs ht hlim hG hfix hy hy' he hc
  let c (j : Fin (p+1)) := e (.inl j)
  let d (k : Fin (p+1)) := -e (.inr k)
  have hd (k) : 0 ≤ d k := by
    apply neg_nonneg.mpr
    apply (hq (.inr k)).2
    filter_upwards [hβ] with i hi
    unfold C
    rw [PairWeights.right]
    split_ifs
    · exact le_rfl
    · exact neg_nonpos.mpr (GeometricIteration.inside_pos hi k).le
  refine ⟨c,d,?_,?_,?_,hd,?_,?_⟩
  · by_contra! h
    have hzero : e = 0 := by
      funext q
      cases q with
      | inl j => exact congrFun h.1 j
      | inr k => exact neg_eq_zero.mp (congrFun h.2 k)
    simp [hzero] at he'
  · rw [Fintype.sum_sum_type] at hs
    simp only [c,d,Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hs
  · rw [Fintype.sum_sum_type] at hu
    simp only [c,d,neg_smul,Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hu
  · intro k hk
    refine le_antisymm (neg_nonpos.mpr ((hq (.inr k)).1 ?_)) (hd k)
    filter_upwards [hk] with i hi
    unfold C
    rw [PairWeights.right,ite_eq_left hi]
  · intro j hj
    apply (hq (.inl j)).1
    filter_upwards [hα,hj] with i hi hji
    unfold C
    rw [PairWeights.left _ _ _ _ hji]
    exact (GeometricIteration.inside_pos hi j).le

end ANNS.ChapterIII.IntersectionCup.Scaled
