module

public import ANNS.ChapterI.GardingFrozenIdentity
public import ANNS.ChapterI.GardingOscillation

/-! # Absorbing the matrix perturbation into the frozen principal energy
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

def BalancedBound (B : Coefficients n r (2*m)) (K : Set (Chart n)) (D : ℝ) : Prop :=
  ∀ v : Fin r → Cut n,(∀ a,tsupport (raw v a) ⊆ K) →
    0 ≤ (balancedEnergy B (raw v)).re ∧
      ∀ (α : MultiIndex n m) (a : Fin r),‖jet α (v a)‖^2 ≤ D * (balancedEnergy B (raw v)).re

theorem balanced_difference {B : Coefficients n r (2*m)} (hδ : 0 ≤ δ)
    (h : ∀ y ∈ K,∀ a z,‖entry A x a z - entry B y a z‖ ≤ δ)
    (hc : ∀ a z,Continuous (fun y ↦ entry B y a z))
    (v : Fin r → Cut n) (hv : ∀ a,tsupport (raw v a) ⊆ K)
    {L : ℝ} (hl : ∀ (α : MultiIndex n m) (a : Fin r),‖jet α (v a)‖^2 ≤ L) :
    ‖balancedEnergy (locked A x) (raw v) - balancedEnergy B (raw v)‖ ≤
      (r : ℝ) * (Fintype.card (TopIndex n r (2*m)) * (δ * L)) := by
  rw [balancedEnergy,balancedEnergy,← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
      balanced_perturb hδ v hl hv (canonicalWord z.1) (canonicalWord_length _) a z.2
        (entry A x a z) (hc a z) (fun y hy ↦ h y hy a z)
  simp only [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _) ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,entry,locked] using h₁

theorem balanced_absorb {B : Coefficients n r (2*m)} (hm : 0 < m) (h : StrongAt A x)
    (hD : 0 < D) (hδ : 0 < δ)
    (hs : 2 * (r : ℝ) * Fintype.card (TopIndex n r (2*m)) * D * δ ≤ 1)
    (hf : ∀ (v : Fin r → Cut n) (α : MultiIndex n m) (a : Fin r),‖jet α (v a)‖^2 ≤ D * frozenEnergy A x v)
    (ho : ∀ y ∈ K,∀ a z,‖entry A x a z - entry B y a z‖ ≤ δ)
    (hc : ∀ a z,Continuous (fun y ↦ entry B y a z)) : BalancedBound B K (2*D) := by
  intro v hv
  have h₁ := balanced_difference hδ.le ho hc v hv (hf v)
  have he := frozenEnergy_nonneg hm h v
  have ht := mul_le_mul_of_nonneg_right hs he
  have hb := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re,← frozenEnergy_eq] at hb
  have hi : frozenEnergy A x v ≤ 2 * (balancedEnergy B (raw v)).re := by linarith only [hb,ht]
  refine ⟨by linarith only [hi,he],fun α a ↦ ?_⟩
  exact (hf v α a).trans ((mul_le_mul_of_nonneg_left hi hD.le).trans_eq (by ring))

end ANNS.EllipticLocal
