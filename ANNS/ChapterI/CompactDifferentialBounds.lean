module

public import ANNS.ChapterI.PartialDerivativeJetBounds
public import ANNS.ChapterI.PartialJetBounds

/-! # Quantitative local differential-operator bounds on compact chart overlaps

All constants are derived from the fixed smooth coefficients and transition
map. The varying input functions are controlled by their genuine derivatives
through the output order plus the differential-operator order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped ContDiff Classical

namespace ANNS.CompactDifferentialBounds
open SmoothPartials SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {U V K : Set E} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)

include hV hK hKV in
theorem mul_partial_bound (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a V)
    {m : ℕ} (β : MultiIndex d m) (k : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : E → ℂ),ContDiffOn ℝ ∞ f V → ∀ x ∈ K,
      ∀ B : ℝ,0 ≤ B → (∀ q ≤ k+m,‖iteratedFDeriv ℝ q f x‖ ≤ B) →
        ‖iteratedFDeriv ℝ k (fun y ↦ a y*coordinatePartial b β f y) x‖ ≤ c*B := by
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound hV hK hKV ha k
  let N := (((canonicalWord β).map b).map (fun v ↦ ‖v‖)).prod
  have hN : 0 ≤ N := List.prod_nonneg (by intro z hz; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz; exact norm_nonneg _)
  let c := ∑ i ∈ Finset.range (k+1),(k.choose i : ℝ)*D*N
  refine ⟨c,Finset.sum_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hD)) hN),?_⟩
  intro f hf x hx B hB hjet
  have hp : ContDiffOn ℝ ∞ (coordinatePartial b β f) V := contDiffOn_word hV hf _
  have H := norm_iteratedFDerivWithin_mul_le ha hp hV.uniqueDiffOn (hKV hx) (n := k) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hV (hKV hx)] at H
  apply H.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),(k.choose i : ℝ)*D*(N*B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hpjet := (norm_jet_partial hV hf b β (k-i) (hKV hx)).trans
        (mul_le_mul_of_nonneg_left (hjet (k-i+m) (by omega)) hN)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hDb i hi' x hx) (Nat.cast_nonneg _))
        hpjet (norm_nonneg _) (by positivity)
    _ = c*B := by
      dsimp only [c]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

variable (φ : E → E) (hφ : ContDiffOn ℝ ∞ φ V) (hφU : MapsTo φ V U)
    {ι : Type*} [Fintype ι]

include hU hV hK hKV hφ hφU in
theorem matrix_jets_bound (A : ι → E → ℂ) (hA : ∀ i,ContDiffOn ℝ ∞ (A i) V) (N : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : ι → E → ℂ),(∀ i,ContDiffOn ℝ ∞ (f i) U) →
      ∀ x ∈ K,∀ B : ℝ,0 ≤ B →
        (∀ i,∀ q ≤ N,∀ α : MultiIndex d q,‖coordinatePartial b α (f i) (φ x)‖ ≤ B) →
        ∀ q ≤ N,‖iteratedFDeriv ℝ q (fun y ↦ ∑ i,A i y*f i (φ y)) x‖ ≤ c*B := by
  obtain ⟨J,hJ,hJb⟩ := PartialJetBounds.jets_up_to_le_of_partials b N
  choose c hc hb using fun q : Fin (N+1) ↦
    CompactJetBounds.sum_mul_comp_bound hU hV hK hKV φ hφ hφU A hA q.val
  let S := ∑ q : Fin (N+1),c q
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ ↦ hc q)
  refine ⟨S*J,mul_nonneg hS hJ,?_⟩
  intro f hf x hx B hB hpartial q hq
  let q' : Fin (N+1) := ⟨q,Nat.lt_succ_of_le hq⟩
  have H := hb q' f hf x hx (J*B) (mul_nonneg hJ hB)
    (fun i t ht ↦ hJb hU (f i) (hf i) (φ x) (hφU (hKV hx)) B hB (hpartial i) t (ht.trans hq))
  calc
    _ ≤ c q'*(J*B) := H
    _ ≤ S*(J*B) := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun t _ ↦ hc t) (Finset.mem_univ q')) (mul_nonneg hJ hB)
    _ = _ := (mul_assoc _ _ _).symm

variable {κ : Type*} [Fintype κ]

def expression (order : κ → ℕ) (β : ∀ j,MultiIndex d (order j))
    (a : κ → E → ℂ) (A : κ → ι → E → ℂ) (f : ι → E → ℂ) (y : E) : ℂ :=
  ∑ j,a j y*coordinatePartial b (β j) (fun z ↦ ∑ i,A j i z*f i (φ z)) y

include hV hφ hφU in
theorem expression_smooth (order : κ → ℕ) (β : ∀ j,MultiIndex d (order j))
    (a : κ → E → ℂ) (ha : ∀ j,ContDiffOn ℝ ∞ (a j) V)
    (A : κ → ι → E → ℂ) (hA : ∀ j i,ContDiffOn ℝ ∞ (A j i) V)
    (f : ι → E → ℂ) (hf : ∀ i,ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (expression b φ order β a A f) V :=
  ContDiffOn.sum (fun j _ ↦ (ha j).mul (contDiffOn_word hV
    (ContDiffOn.sum (fun i _ ↦ (hA j i).mul ((hf i).comp hφ hφU))) _))

include hU hV hK hKV hφ hφU in
theorem expression_partial_bound (order : κ → ℕ) (β : ∀ j,MultiIndex d (order j))
    (a : κ → E → ℂ) (ha : ∀ j,ContDiffOn ℝ ∞ (a j) V)
    (A : κ → ι → E → ℂ) (hA : ∀ j i,ContDiffOn ℝ ∞ (A j i) V)
    (k m : ℕ) (hm : ∀ j,order j ≤ m) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : ι → E → ℂ),(∀ i,ContDiffOn ℝ ∞ (f i) U) →
      ∀ x ∈ K,∀ B : ℝ,0 ≤ B →
        (∀ i,∀ q ≤ k+m,∀ α : MultiIndex d q,‖coordinatePartial b α (f i) (φ x)‖ ≤ B) →
        ∀ α : MultiIndex d k,‖coordinatePartial b α (expression b φ order β a A f) x‖ ≤ c*B := by
  choose c hc hb using fun j ↦ mul_partial_bound b hV hK hKV (a j) (ha j) (β j) k
  choose d hd hdb using fun j ↦ matrix_jets_bound b hU hV hK hKV φ hφ hφU (A j) (hA j) (k+m)
  refine ⟨‖coefficientsCLM b k‖*(∑ j,c j*d j),
    mul_nonneg (norm_nonneg (coefficientsCLM b k)) (Finset.sum_nonneg (fun j _ ↦ mul_nonneg (hc j) (hd j))),?_⟩
  intro f hf x hx B hB hpartial α
  have hinner (j : κ) : ContDiffOn ℝ ∞ (fun y ↦ ∑ i,A j i y*f i (φ y)) V :=
    ContDiffOn.sum (fun i _ ↦ (hA j i).mul ((hf i).comp hφ hφU))
  have hsmooth (j : κ) : ContDiffOn ℝ ∞
      (fun y ↦ a j y*coordinatePartial b (β j) (fun z ↦ ∑ i,A j i z*f i (φ z)) y) V :=
    (ha j).mul (contDiffOn_word hV (hinner j) _)
  apply (PartialJetBounds.partial_le_norm_jet b hV
    (expression_smooth b hV φ hφ hφU order β a ha A hA f hf) (hKV hx) α).trans
  have H : ‖iteratedFDeriv ℝ k (expression b φ order β a A f) x‖ ≤ (∑ j,c j*d j)*B := by
    change ‖iteratedFDeriv ℝ k (fun y ↦ ∑ j,a j y*coordinatePartial b (β j)
      (fun z ↦ ∑ i,A j i z*f i (φ z)) y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (n := k)
      (fun j _ ↦ ((hsmooth j).contDiffAt (hV.mem_nhds (hKV hx))).of_le (by simp))]
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact (hb j _ (hinner j) x hx (d j*B) (mul_nonneg (hd j) hB)
      (fun q hq ↦ hdb j f hf x hx B hB hpartial q (by have := hm j; omega))).trans_eq
        (mul_assoc _ _ _).symm
  exact (mul_le_mul_of_nonneg_left H (norm_nonneg (coefficientsCLM b k))).trans_eq (mul_assoc _ _ _).symm

end ANNS.CompactDifferentialBounds
