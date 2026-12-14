module

public import ANNS.ChapterI.GardingBalanced

/-! # Perturbing one balanced principal term without losing a derivative
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

variable {K : Set (Chart n)} {D δ : ℝ}

theorem word_energy (v : Fin r → Cut n) {L : ℝ}
    (hl : ∀ (α : MultiIndex n m) (a : Fin r),‖jet α (v a)‖^2 ≤ L)
    (w : List (Fin n)) (hw : w.length = m) (a : Fin r) :
    ∃ u : L2Chart n,u =ᵐ[volume] diff w (raw v a) ∧ ‖u‖^2 ≤ L := by
  obtain ⟨α,hα⟩ := index_of_word w hw
  refine ⟨jet α (v a),?_,hl α a⟩
  filter_upwards [jet_ae α (v a)] with y hy
  exact hy.trans (diff_index isOpen_univ (smooth _ _ (v a).val).contDiffOn hα (mem_univ y)).symm

theorem balanced_perturb {L : ℝ} (hδ : 0 ≤ δ) (v : Fin r → Cut n)
    (hl : ∀ (α : MultiIndex n m) (a : Fin r),‖jet α (v a)‖^2 ≤ L)
    (hv : ∀ a,tsupport (raw v a) ⊆ K)
    (w : List (Fin n)) (hw : w.length = 2*m) (a b : Fin r) (d : ℂ) {c : Chart n → ℂ}
    (hc : Continuous c) (h : ∀ y ∈ K,‖d-c y‖ ≤ δ) :
    ‖balancedTerm m (fun _ ↦ d) w (raw v a) (raw v b) -
      balancedTerm m c w (raw v a) (raw v b)‖ ≤ δ * L := by
  let p := (w.take m).reverse
  let q := w.drop m
  have hp : p.length = m := by rw [List.length_reverse,List.length_take,hw]; omega
  have hq : q.length = m := by rw [List.length_drop,hw]; omega
  obtain ⟨u,hu,h₁⟩ := word_energy v hl p hp a
  obtain ⟨z,hz,h₂⟩ := word_energy v hl q hq b
  have h₃ : ‖u‖ * ‖z‖ ≤ L := by nlinarith [sq_nonneg (‖u‖-‖z‖)]
  have h₄ := scalar_perturb hδ hu hz (diff_smooth_global p (smooth _ _ (v a).val)).continuous
    (diff_smooth_global q (smooth _ _ (v b).val)).continuous hc
    (wordCut p (v a)).property ((diff_support p _).trans (hv a)) d h
  rw [balancedTerm,balancedTerm,movedTerm,movedTerm,← mul_sub,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul]
  exact h₄.trans ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left h₃ hδ))

end ANNS.EllipticLocal
