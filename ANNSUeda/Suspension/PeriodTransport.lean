module

public import ANNSUeda.Suspension.AverageGerm

/-! # ANNS IV.7. Transport across the compact fundamental parallelogram. -/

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

namespace Solution

variable {S} (L : Solution S)

def Full (w : ℂ) : Prop :=
   ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (s*S.τ+t,w) ∈ L.U

theorem full : ∀ᶠ w in 𝓝 (0:ℂ), L.Full w := by
  have h : ∀ᶠ w in 𝓝 (0:ℂ), ∀ y ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (y.1*S.τ+y.2,w) ∈ L.U := by
    apply tube (isCompact_Icc.prod isCompact_Icc)
    intro y hy
    have hz : (y.1*S.τ+y.2) ∈ S.strip := by
      apply S.contains
      · simpa using mul_nonneg hy.1.1 S.upper.le
      · simpa using mul_le_of_le_one_left S.upper.le hy.1.2
    have hc : ContinuousAt (fun p : ℂ × ℝ × ℝ => (p.2.1*S.τ+p.2.2,p.1)) (0,y) := by
      fun_prop
    exact hc.preimage_mem_nhds (L.isOpen.mem_nhds (L.zero _ hz))
  filter_upwards [h] with w hw s hs t ht
  exact hw (s,t) ⟨hs,ht⟩

theorem periodic {z w : ℂ} (hz : (z,w) ∈ L.U) (hu : (z+1,w) ∈ L.U) :
    L.H (z+1,w) = L.H (z,w) := by
  have he : (z+1).im = z.im := by simp
  have h : S.Related (z+1,w) (z,w) := by
    refine ⟨?_,.inl ⟨he,rfl⟩⟩
    simp only [map_add,S.one,add_zero]
  rw [L.action hu hz h,S.factor_level he,one_mul]

theorem crossing {z w : ℂ} (hz : (z,S.f w) ∈ L.U) (hu : (S.τ+z,w) ∈ L.U) :
    L.H (z,S.f w) = S.μ * L.H (S.τ+z,w) := by
  have he : (S.τ+z).im = z.im + S.τ.im := by simp [add_comm]
  have h : S.Related (z,S.f w) (S.τ+z,w) := by
    refine ⟨?_,.inr (.inl ⟨he,rfl⟩)⟩
    simp only [map_add,S.tau,zero_add]
  rw [L.action hz hu h,S.factor_up he]

theorem transport (hw : L.Full w) :
    (∫ t : ℝ in 0..1,L.H (S.τ+t,w)) = L.average w := by
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℂ 1 (fun y => L.H (y,w)) (s*S.τ+t) :=
    ((L.regular _ (hw s hs t ht)).of_le (by simp)).comp (s*S.τ+t)
      (f := fun y => (y,w)) (contDiffAt_id.prodMk contDiffAt_const)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      L.H (s*S.τ+1,w) = L.H (s*S.τ,w) := L.periodic
    (by simpa using hw s hs 0 (left_mem_Icc.mpr zero_le_one))
    (by simpa using hw s hs 1 (right_mem_Icc.mpr zero_le_one))
  simpa only [horizontal,average,zero_add] using move_horizontal hd hp

theorem conjugacy : ∀ᶠ w in 𝓝 (0:ℂ), L.average (S.f w) = S.μ * L.average w := by
  have ht : Tendsto S.f (𝓝 0) (𝓝 0) := by
    simpa only [S.germ.fixed] using (S.f.continuousAt S.germ.zero).tendsto
  filter_upwards [L.full,ht.eventually L.full] with w hw hv
  rw [← L.transport hw,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le zero_le_one] at ht'
  exact L.crossing (by simpa using hv 0 (left_mem_Icc.mpr zero_le_one) t ht')
    (by simpa using hw 1 (right_mem_Icc.mpr zero_le_one) t ht')

end Solution

end Data

end
end ANNS.ChapterIV.Suspension
