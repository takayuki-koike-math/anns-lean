module

public import ANNS.Foundations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform higher-derivative bounds for actual compact coordinate changes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.CompactJetBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)

include hU hK hKU in
/-- All derivatives through a fixed order have one bound on a compact inside the smooth domain. -/
theorem exists_jet_bound {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ q ≤ n,∀ x ∈ K,‖iteratedFDeriv ℝ q f x‖ ≤ D := by
  classical
  have hb (q : Fin (n+1)) : ∃ a : ℝ,∀ x ∈ K,‖iteratedFDeriv ℝ q.val f x‖ ≤ a := by
    have hc : ContinuousOn (iteratedFDerivWithin ℝ q.val f U) K :=
      (hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU
    obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨a,fun x hx ↦ ?_⟩
    simpa only [iteratedFDerivWithin_of_isOpen q.val hU (hKU hx)] using ha x hx
  choose a ha using hb
  let D := 1+∑ q : Fin (n+1),max (a q) 0
  have hsum : 0 ≤ ∑ q : Fin (n+1),max (a q) 0 := Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _)
  refine ⟨D,by dsimp [D]; linarith,?_⟩
  intro q hq x hx
  let i : Fin (n+1) := ⟨q,Nat.lt_succ_of_le hq⟩
  have hi : max (a i) 0 ≤ ∑ j : Fin (n+1),max (a j) 0 :=
    Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
  exact (ha i x hx).trans ((le_max_left _ _).trans (hi.trans (by dsimp [D]; linarith)))

include hU hK hKU in
theorem exists_jet_power_bound {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ q,1 ≤ q → q ≤ n → ∀ x ∈ K,‖iteratedFDeriv ℝ q f x‖ ≤ D^q := by
  obtain ⟨D,hD,hb⟩ := exists_jet_bound hU hK hKU hf n
  exact ⟨D,hD,fun q hq hn x hx ↦ (hb q hn x hx).trans (le_self_pow₀ hD (by omega))⟩

variable {V S : Set E} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    (φ : E → E) (hφ : ContDiffOn ℝ ∞ φ V) (hφU : MapsTo φ V U)
    (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a V)

include hU hV hS hSV hφ hφU ha in
/-- The higher chain rule and Leibniz rule give a constant independent of the varying function. -/
theorem mul_comp_bound (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : E → ℂ),ContDiffOn ℝ ∞ f U →
      ∀ x ∈ S,∀ B : ℝ,0 ≤ B →
        (∀ q ≤ n,‖iteratedFDeriv ℝ q f (φ x)‖ ≤ B) →
        ‖iteratedFDeriv ℝ n (fun y ↦ a y * f (φ y)) x‖ ≤ c * B := by
  obtain ⟨A,hA,hAb⟩ := exists_jet_bound hV hS hSV ha n
  obtain ⟨D,hD,hDb⟩ := exists_jet_power_bound hV hS hSV hφ n
  let c := ∑ i ∈ Finset.range (n+1),(n.choose i : ℝ) * A * ((n-i).factorial : ℝ) * D^(n-i)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  refine ⟨c,Finset.sum_nonneg (fun i _ ↦ by positivity),?_⟩
  intro f hf x hx B hB hb
  have hxV := hSV hx
  have hcomp (q : ℕ) (hq : q ≤ n) :
      ‖iteratedFDeriv ℝ q (f ∘ φ) x‖ ≤ q.factorial * B * D^q := by
    have hh := norm_iteratedFDerivWithin_comp_le hf hφ (n := q) (by simp)
      hU.uniqueDiffOn hV.uniqueDiffOn hφU hxV
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hU (hφU hxV)]
        exact hb i (hi.trans hq))
      (fun i hi hn ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hV hxV]
        exact hDb i hi (hn.trans hq) x hx)
    simpa only [iteratedFDerivWithin_of_isOpen q hV hxV] using hh
  have hmul := norm_iteratedFDerivWithin_mul_le ha (hf.comp hφ hφU) hV.uniqueDiffOn hxV
    (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hV hxV] at hmul
  apply hmul.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1),(n.choose i : ℝ) * A *
        ((n-i).factorial * B * D^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAb i hn x hx) (Nat.cast_nonneg _))
        (hcomp (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = c * B := by
      dsimp only [c]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

include hU hV hS hSV hφ hφU in
/-- Each finite row of a smooth transition matrix satisfies the same type of jet estimate. -/
theorem sum_mul_comp_bound {ι : Type*} [Fintype ι] (A : ι → E → ℂ)
    (hA : ∀ i,ContDiffOn ℝ ∞ (A i) V) (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : ι → E → ℂ),(∀ i,ContDiffOn ℝ ∞ (f i) U) →
      ∀ x ∈ S,∀ B : ℝ,0 ≤ B →
        (∀ i,∀ q ≤ n,‖iteratedFDeriv ℝ q (f i) (φ x)‖ ≤ B) →
        ‖iteratedFDeriv ℝ n (fun y ↦ ∑ i,A i y * f i (φ y)) x‖ ≤ c * B := by
  have hb (i : ι) := mul_comp_bound hU hV hS hSV φ hφ hφU (A i) (hA i) n
  choose c hc hbound using hb
  refine ⟨∑ i,c i,Finset.sum_nonneg (fun i _ ↦ hc i),?_⟩
  intro f hf x hx B hB hjet
  rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (n := n)
    (f := fun i y ↦ A i y * f i (φ y)) (fun i _ ↦
    (((hA i).mul ((hf i).comp hφ hφU)).contDiffAt (hV.mem_nhds (hSV hx))).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ ↦ hbound i (f i) (hf i) x hx B hB (hjet i))

end ANNS.CompactJetBounds
