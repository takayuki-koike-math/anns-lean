module

public import ANNS.ChapterIII.CircleConvergents
public import ANNS.ChapterIII.CircleStretch

/-! # Injectivity of the monotone factor in Denjoy's theorem

If the factor collapses an interval, the images of the interval at the
convergent denominators give, after integer translations, infinitely many
disjoint intervals in a bounded interval with a common positive lower
bound on their lengths.
-/

@[expose] public section

open Function Filter Topology

namespace ANNS.ChapterIII.Dynamics.Denjoy

open Convergents
noncomputable section

private theorem no_separation {D : ℝ} (hd : 0 < D) {u v : ℝ} (X : ℕ → ℝ)
    (hb : ∀ n, X n ∈ Set.Icc u v) (h : ∀ n m, n < m → D ≤ |X n - X m|) : False := by
  obtain ⟨z,_,σ,hσ,hz⟩ := isCompact_Icc.tendsto_subseq hb
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hz (D/2) (half_pos hd)
  have h1 : dist (X (σ n)) z < D/2 := hn n le_rfl
  have h2 : dist (X (σ (n+1))) z < D/2 := hn (n+1) (by omega)
  specialize h _ _ (hσ (Nat.lt_succ_self n))
  rw [← Real.dist_eq] at h
  linarith [dist_triangle_right (X (σ n)) (X (σ (n+1))) z]

private theorem factor_gap {H : CircleDeg1Lift} {x y : ℝ} (h : H x < H y) : x < y :=
  lt_of_not_ge fun hy => h.not_ge (H.monotone hy)

/-- Adding an integer to a rotation number changes numerators only. -/
theorem shifted_approximant {θ : ℝ} (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℤ) (n : ℕ) :
    IsCoprime (num θ n + den θ n * k) (den θ n : ℤ) ∧
    den θ n * (θ + k) - ((num θ n + den θ n * k : ℤ) : ℝ) = err θ n ∧
    |err θ n| < 1 / (den θ n : ℝ) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,v,hw⟩ := bezout hθ h n
    refine ⟨u,v-u*k,?_⟩
    linear_combination hw
  · unfold err
    push_cast
    ring
  · have hp : 0 < (den θ n : ℝ) := by exact_mod_cast den_pos hθ h n
    have hq : (den θ n:ℝ) ≤ den θ (n+1) := by
      exact_mod_cast le_trans (Nat.le_add_right _ _) (den_step hθ h n)
    exact (error_bound hθ h n).trans_le (one_div_le_one_div_of_le hp hq)

theorem no_collapsed_interval (F : CircleDeg1Liftˣ)
    (hf : ContDiff ℝ 2 (F : CircleDeg1Lift))
    (hg : Differentiable ℝ (↑F⁻¹ : CircleDeg1Lift))
    {H : CircleDeg1Lift} {θ : ℝ} (hθ : Irrational θ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ)
    (hs : ∀ x, H ((F : CircleDeg1Lift) x) = H x + (θ + k)) : StrictMono H := by
  obtain ⟨D,hD,hd⟩ := bounded_stretch F hf hg hs
  intro x y hxy
  by_contra! hle
  have he := le_antisymm (H.monotone hxy.le) hle
  let p (n : ℕ) : ℤ := num θ n + den θ n * k
  let X (z : ℝ) (n : ℕ) := (F : CircleDeg1Lift)^[den θ n] z + ((-p n : ℤ):ℝ)
  have hx (z : ℝ) (n : ℕ) : H (X z n) = H z + err θ n := by
    unfold X
    rw [H.map_add_int, factor_iterate hs, Int.cast_neg,
      add_assoc, ← sub_eq_add_neg]
    exact congrArg (H z + ·) (shifted_approximant hθ h k n).2.1
  have hlen (n : ℕ) : D * (y-x) ≤ X y n - X x n := by
    obtain ⟨hc,hr,hb⟩ := shifted_approximant hθ h k n
    have hr' : |(den θ n : ℝ)*(θ+k) - (p n:ℝ)| < 1 / (den θ n:ℝ) := by
      rw [show (den θ n : ℝ)*(θ+k) - (p n:ℝ) = err θ n from hr]
      exact hb
    unfold X
    rw [add_sub_add_right_eq_sub]
    exact hd (p n) _ hc (den_pos hθ h n) hr' _ _ hxy
  apply no_separation (mul_pos hD (sub_pos.mpr hxy)) (u := x-1) (v := x+1) (X x)
  · intro n
    have hn : 1 ≤ (den θ n : ℝ) := by exact_mod_cast (show 1 ≤ den θ n from den_pos hθ h n)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (((shifted_approximant hθ h k n).2.2).trans_le
      (one_div_le_one_div_of_le zero_lt_one hn) |>.trans_le ((one_div_one : (1:ℝ)/1 = 1).le))
    refine ⟨(factor_gap (H := H) ?_).le, (factor_gap (H := H) ?_).le⟩
    · have ha := H.map_add_one (x-1)
      rw [sub_add_cancel] at ha
      rw [hx]
      linarith
    · rw [H.map_add_one,hx]
      linarith
  · intro n m hnm
    have hdec : StrictAnti (fun j => |err θ j|) := strictAnti_nat_of_succ_lt (error_decr hθ h)
    have hne : err θ n ≠ err θ m := fun e => (hdec hnm).ne (congrArg abs e.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : X y n < X x m := factor_gap (H := H) (by rw [hx,hx,he]; linarith)
      exact le_trans (by linarith [hlen n] : D * (y-x) ≤ -(X x n - X x m)) (neg_le_abs _)
    · have hm : X y m < X x n := factor_gap (H := H) (by rw [hx,hx,he]; linarith)
      exact le_trans (by linarith [hlen m] : D * (y-x) ≤ X x n - X x m) (le_abs_self _)

end
end ANNS.ChapterIII.Dynamics.Denjoy
