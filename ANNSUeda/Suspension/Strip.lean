module

public import ANNSUeda.Suspension.Periods

/-! # ANNS IV.7. The two seams of a strip of width strictly between one and two periods. -/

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

def strip : Set ℂ := {z | -S.τ.im/4 < z.im ∧ z.im < 5*S.τ.im/4}

def window : Set (ℂ × ℂ) := S.strip ×ˢ S.f.source

theorem open_strip : IsOpen S.strip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem open_window : IsOpen S.window := S.open_strip.prod S.f.open_source

theorem contains (hz : 0 ≤ z.im) (ht : z.im ≤ S.τ.im) : z ∈ S.strip := by
  constructor <;> linarith [S.upper]

theorem middle (hz : z ∈ S.strip) : (z,0) ∈ S.window := ⟨hz,S.germ.zero⟩

theorem excludes (hz : z ∈ S.strip) (hw : w ∈ S.strip) :
    z.im ≠ w.im + S.τ.im + S.τ.im := by
  obtain ⟨_,h⟩ := hz
  obtain ⟨h',_⟩ := hw
  linarith [S.upper]

theorem base_vertical (he : S.base z = S.base w) :
    ∃ n : ℤ,z.im = w.im + (n:ℝ)*S.τ.im := by
  obtain ⟨m,n,h⟩ := S.period_iff.mp (show S.base (z-w) = 0 by rw [map_sub,he,sub_self])
  have hi := congrArg Complex.im h
  simp at hi
  exact ⟨n,by linarith⟩

theorem alternatives (hz : z ∈ S.strip) (hw : w ∈ S.strip) (he : S.base z = S.base w) :
    z.im = w.im ∨ w.im = z.im + S.τ.im ∨ z.im = w.im + S.τ.im := by
  obtain ⟨n,hn⟩ := S.base_vertical he
  have hlt : n < 2 := by
    by_contra! h
    have hb := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by exact_mod_cast h) S.upper.le
    obtain ⟨_,h₁⟩ := hz
    obtain ⟨h₂,_⟩ := hw
    linarith [S.upper]
  have hgt : -2 < n := by
    by_contra! h
    have hb := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ -2 by exact_mod_cast h) S.upper.le
    obtain ⟨h₁,_⟩ := hz
    obtain ⟨_,h₂⟩ := hw
    linarith [S.upper]
  interval_cases n <;> norm_num at hn <;> first | left; linarith | right; left; linarith | right; right; linarith

end Data

end
end ANNS.ChapterIV.Suspension
