module

public import ANNSUeda.Suspension.AnnularBase

/-! # ANNS IV.7. The two annuli and a sufficient quantitative condition on the width. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {ε : ℝ} {ζ ξ : ℂ}

def innerA := {ζ : ℂ | ‖S.annularRatio‖⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 1}
def collar (ε : ℝ) := {ζ : ℂ | 1-ε < ‖ζ‖ ∧ ‖ζ‖ < 1+ε}

def Narrow (ε : ℝ) : Prop :=
  0 < ε ∧ ‖cyl (-(S.τ/4))‖ < 1-ε ∧ 1+ε < ‖cyl (S.τ/4)‖

theorem narrow_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,S.Narrow ε := by
  have hl : ‖cyl (-(S.τ/4))‖ < 1 :=
    cyl_neg.mpr (by simp;linarith [S.upper])
  have hr : 1 < ‖cyl (S.τ/4)‖ :=
    cyl_pos.mpr (by simp;linarith [S.upper])
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hl)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hr))] with ε h h1 h2
  exact ⟨h,by linarith [show ε < _ from h1],by linarith [show ε < _ from h2]⟩

theorem width : ∃ ε, S.Narrow ε := S.narrow_small.exists

theorem open_innerA : IsOpen S.innerA :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem open_collar (ε : ℝ) : IsOpen (collar ε) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem cyl_inner : cyl z ∈ S.innerA ↔ -S.τ.im < z.im ∧ z.im < 0 := by
  have he : ‖cyl (-S.τ)‖ = ‖S.annularRatio‖⁻¹ := by
    rw [annularRatio,cyl,cyl,mul_neg,Complex.exp_neg,norm_inv]
  change ‖S.annularRatio‖⁻¹ < ‖cyl z‖ ∧ ‖cyl z‖ < 1 ↔ _
  rw [← he,cyl_lt,cyl_neg,Complex.neg_im]

theorem inner_ne_zero (h : ζ ∈ S.innerA) : ζ ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (inv_nonneg.mpr (norm_nonneg _)) h.1)

theorem inner_height (h : ζ ∈ S.innerA) :
    -S.τ.im < (logarithm ζ).im ∧ (logarithm ζ).im < 0 :=
  S.cyl_inner.mp (by rwa [cyl_log (S.inner_ne_zero h)])

theorem collar_ne_zero (he : S.Narrow ε) (h : ζ ∈ collar ε) : ζ ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (he.2.1.trans h.1))

theorem collar_height (he : S.Narrow ε) (h : ζ ∈ collar ε) :
    -S.τ.im/4 < (logarithm ζ).im ∧ (logarithm ζ).im < S.τ.im/4 := by
  have ht := cyl_log (S.collar_ne_zero he h)
  have h1 := cyl_lt.mp ((he.2.1.trans h.1).trans_eq (congrArg norm ht).symm)
  have h2 := cyl_lt.mp ((congrArg norm ht).trans_lt (h.2.trans he.2.2))
  simp at h1 h2
  constructor <;> linarith

end Data

end
end ANNS.ChapterIV.Suspension
