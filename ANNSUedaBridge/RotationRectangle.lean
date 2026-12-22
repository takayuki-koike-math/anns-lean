module

public import ANNSUedaBridge.RotationBarrier

/-! # ANNS V.3.6. Compact periods and maxima on the horizontal circles. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.OneVariable InnerProductSpace MeasureTheory Metric Real
open Plurisubharmonic
namespace Horizontal
variable {U : Set ℂ} {g : ℂ → ℝ} {x z : ℂ} {a b c m ε : ℝ}
variable {S : Data}

def rect (a b : ℝ) := {x : ℂ | x.re ∈ Icc (0:ℝ) 1 ∧ x.im ∈ Icc a b}

theorem rect_compact (a b : ℝ) : IsCompact (rect a b) := by
  let F := fun y : ℝ × ℝ => (y.1:ℂ) + y.2 * Complex.I
  have he : rect a b = F '' (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
    ext z
    constructor
    · exact fun h => ⟨(z.re,z.im),h,Complex.re_add_im z⟩
    rintro ⟨⟨s,t⟩,h,rfl⟩
    simpa [rect,F] using (show s ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc a b from h)
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image (by unfold F; fun_prop)

theorem rect_nonempty (ha : a ≤ b) : (rect a b).Nonempty :=
  ⟨a * Complex.I,by simpa [rect] using ha⟩

def Height (S : Data) (a : ℝ) := -S.τ.im/4 < a ∧ a < 5*S.τ.im/4

theorem band (ha : Height S a) (hb : Height S b) (hx : x.im ∈ Icc a b) :
    x ∈ S.strip := ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩

def Periodic (S : Data) (g : ℂ → ℝ) := ∀ z ∈ S.strip, ∀ n : ℤ, g (z - n) = g z

theorem reduce (hg : Periodic S g) (ha : Height S a) (hb : Height S b)
    (hx : x.im ∈ Icc a b) : ∃ z ∈ rect a b, g z = g x := by
  let n := ⌊x.re⌋
  have hn : (n:ℝ) ≤ x.re := Int.floor_le _
  have ht : x.re < (n:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨x - n,⟨?_,by simpa using hx⟩,hg x (band ha hb hx) n⟩
  simp only [Complex.sub_re,Complex.intCast_re,mem_Icc]
  constructor <;> linarith

def peak (g : ℂ → ℝ) (a : ℝ) : ℝ := sSup (g '' rect a a)

theorem peak_at (hg : ContinuousOn g S.strip) (ha : Height S a) :
    ∃ z ∈ rect a a, g z = peak g a := by
  have hu : ContinuousOn g (rect a a) := hg.mono fun _ hz => band ha ha hz.2
  obtain ⟨z,hz,hm⟩ := (rect_compact a a).exists_isMaxOn (rect_nonempty le_rfl) hu
  exact ⟨z,hz,((show IsGreatest (g '' rect a a) (g z) from
    ⟨mem_image_of_mem _ hz,by rintro _ ⟨x,hx,rfl⟩; exact hm hx⟩).csSup_eq).symm⟩

theorem le_peak (hg : ContinuousOn g S.strip) (hp : Periodic S g) (ha : Height S a)
    (hx : x.im = a) : g x ≤ peak g a := by
  obtain ⟨z,hz,he⟩ := reduce hp ha ha (show x.im ∈ Icc a a by simp [hx])
  rw [← he]
  exact le_csSup ((rect_compact a a).bddAbove_image (hg.mono fun _ h => band ha ha h.2))
    (mem_image_of_mem _ hz)

theorem level (hx : x ∈ rect a a) : x.im = a := hx.2.2.antisymm hx.2.1

end Horizontal

end
end ANNS.ChapterIV.Suspension
