module

public import ANNS.ChapterI.EllipticTestSplit

/-! # Uniform Sobolev bounds for the parametrix tests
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
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

theorem highJet_bound (h : EllipticAt A x) (hm : 0 < m) :
    ∃ C : ℕ → ℝ, ∀ g : Fin r → FrequencyTest n,(∀ a, ‖compactL2 volume (g a)‖ ≤ 2) →
      ∀ w : List (Fin n),w.length ≤ m → ∀ b,
      ‖physicalJet w (highData h g b)‖ ≤ C w.length := by
  obtain ⟨D,hD,hb⟩ := homogeneous_bound hm h
  refine ⟨fun k ↦ ‖angularUnit‖ ^ k * (D / ‖angularUnit ^ m‖) * ∑ _a : Fin r,(2:ℝ),?_⟩
  intro g hg w hw b
  rw [← (chartFourier n).norm_map]
  have h₁ : ∀ᵐ y ∂volume, ‖chartFourier n (physicalJet w (highData h g b)) y‖ ≤
      (‖angularUnit‖ ^ w.length * (D / ‖angularUnit ^ m‖)) *
        ∑ a, ‖compactL2 volume (g a) y‖ := by
    filter_upwards [physicalJet_transform w (highData h g b),
      sum_norm_representatives (fun a ↦ compactL2 volume (g a))
        (fun a ↦ compactL2_ae volume (g a))] with y hy hz
    rw [hy,hz]
    exact highData_bound h hD.le hb g w hw b y
  exact (l2_sum_bound _ _ (by positivity) h₁).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hg a) (by positivity))

theorem lowJet_bound (g : FrequencyTest n) (hg : ‖compactL2 volume g‖ ≤ 2)
    (w : List (Fin n)) :
    ‖physicalJet w (lowData g)‖ ≤ ‖angularUnit‖ ^ w.length * 2 ^ w.length * 2 := by
  let c := ‖angularUnit‖ ^ w.length * 2 ^ w.length
  rw [← (chartFourier n).norm_map]
  calc
    _ ≤ ‖c • compactL2 volume g‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [physicalJet_transform w (lowData g),Lp.coeFn_smul c (compactL2 volume g),
        compactL2_ae volume g] with y hy hz he
      rw [hy,hz,Pi.smul_apply,norm_smul,he,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
      exact lowData_bound _ _ _
    _ ≤ _ := by
      rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
      exact mul_le_mul_of_nonneg_left hg (by unfold c; positivity)

end ANNS.EllipticLocal
