module

public import ANNSUeda.Suspension.StripCover

/-! # ANNS IV.7. The integer sheet displacement on an overlap. -/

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

def index (p q : ℂ × ℂ) : ℤ :=
  if p.1.im = q.1.im then 0 else if q.1.im = p.1.im + S.τ.im then 1 else -1

theorem index_zero (h : p.1.im = q.1.im) : S.index p q = 0 := ite_eq_left h

theorem index_up (h : q.1.im = p.1.im + S.τ.im) : S.index p q = 1 := by
  rw [index,ite_eq_right (show p.1.im ≠ q.1.im by linarith [S.upper]),ite_eq_left h]

theorem index_down (h : p.1.im = q.1.im + S.τ.im) : S.index p q = -1 := by
  rw [index,ite_eq_right (show p.1.im ≠ q.1.im by linarith [S.upper]),
    ite_eq_right (show q.1.im ≠ p.1.im + S.τ.im by linarith [S.upper])]

theorem index_value (h : S.Related p q) :
    (S.index p q : ℝ) * S.τ.im = q.1.im - p.1.im := by
  rcases h.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · rw [S.index_zero a,a]; simp
  · rw [S.index_up a,a]; simp
  · rw [S.index_down a,a]; push_cast; ring

theorem index_unique {m n : ℤ} (h : (m:ℝ) * S.τ.im = n * S.τ.im) : m = n := by
  exact_mod_cast mul_right_cancel₀ S.upper.ne' h

theorem index_add (hp : p ∈ S.window) (hr : r ∈ S.window) (h : S.Related p q)
    (k : S.Related q r) : S.index p q + S.index q r = S.index p r := by
  apply S.index_unique
  rw [Int.cast_add, add_mul,S.index_value h,S.index_value k,S.index_value (S.related_trans hp hr h k)]
  ring

theorem index_self (p : ℂ × ℂ) : S.index p p = 0 := S.index_zero rfl

theorem index_change {a : ℂ} (hp : p ∈ S.window) (hx : S.point p ∈ (S.chart a).source) :
    ∀ᶠ t in 𝓝 p,S.index t (S.chart a (S.point t)) = S.index p (S.chart a (S.point p)) := by
  let q := S.chart a (S.point p)
  have hq : q ∈ S.box a := (S.chart a).map_source hx
  have he : S.point p = S.point q := (S.point_chart hx).symm
  have hr := (S.point_eq hp hq.1).mp he
  have h := (S.change_at hp hq he).1
  filter_upwards [h,(S.movement hp hq.1 hr).2.2] with t ht hu
  change S.chart a (S.point t) = S.move p q t at ht
  rw [ht]
  apply S.index_unique
  rw [S.index_value hu,S.index_value hr]
  simp only [move,slide,Complex.add_im,Complex.sub_im]
  ring

theorem chart_related {a b : ℂ} {x : S.Surface}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (S.chart b).source) :
    S.Related (S.chart a x) (S.chart b x) :=
  (S.point_eq (S.chart_window ha) (S.chart_window hb)).mp
    ((S.point_chart ha).trans (S.point_chart hb).symm)

theorem index_locally {a b : ℂ} {x : S.Surface}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (S.chart b).source) :
    ∀ᶠ y in 𝓝 x,S.index (S.chart a y) (S.chart b y) = S.index (S.chart a x) (S.chart b x) := by
  have h := S.index_change (a := b) (S.chart_window ha) (by rwa [S.point_chart ha])
  rw [S.point_chart ha] at h
  filter_upwards [(S.chart a).open_source.mem_nhds ha,
    ((S.chart a).continuousAt ha).eventually h] with y hy hv
  rwa [S.point_chart hy] at hv

end Data

end
end ANNS.ChapterIV.Suspension
