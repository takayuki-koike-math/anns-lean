module

public import ANNSUeda.Suspension.ExactOrder

/-! # ANNS IV.7. Pull back a compatible linearizing system to the strip. -/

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

open SmoothCurve

variable {S} {hu : ‖S.μ‖ = 1} {J : Type} {Ω : Set S.Surface}
    {B : System S.center J Ω} {ι : J → ℂ}

namespace Lift

def represented (B : System S.center J Ω) (p : ℂ × ℂ) : Prop :=
  ∃ i, S.point p ∈ B.domain i

def localValue (B : System S.center J Ω) (ι : J → ℂ) (i : J) (p : ℂ × ℂ) :=
  S.factor p (S.chart (ι i) (S.point p)) * B.coord i (S.point p)

def sectionValue (B : System S.center J Ω) (ι : J → ℂ) (p : ℂ × ℂ) : ℂ :=
  if h : represented B p then localValue B ι h.choose p else 0

theorem local_eq (hm : (S.system hu).Matches B ι) (hl : B.Linear)
    (hp : p ∈ S.window) {i : J} (hi : S.point p ∈ B.domain i) :
    sectionValue B ι p = localValue B ι i p := by
  have hr : represented B p := ⟨i,hi⟩
  let j := hr.choose
  have hj : S.point p ∈ B.domain j := hr.choose_spec
  have ha : S.point p ∈ (S.chart (ι j)).source := hm.sub j hj
  have hb : S.point p ∈ (S.chart (ι i)).source := hm.sub i hi
  have he := S.factor_mul hp (S.chart_window hb)
    ((S.point_eq hp (S.chart_window ha)).mp (S.point_chart ha).symm)
    (S.chart_related ha hb)
  rw [sectionValue,dite_eq_left hr]
  change S.factor p _ * B.coord j (S.point p) = S.factor p _ * B.coord i (S.point p)
  rw [hl j i _ ⟨hj,hi⟩,hm.transition j i _ ⟨hj,hi⟩,← mul_assoc]
  exact congrArg (· * B.coord i (S.point p)) he

theorem near (hm : (S.system hu).Matches B ι) (hl : B.Linear)
    (hp : p ∈ S.window) {i : J} (hi : S.point p ∈ B.domain i) :
    sectionValue B ι =ᶠ[𝓝 p] fun t =>
      S.factor p (S.chart (ι i) (S.point p)) * B.coord i (S.point t) := by
  have ha : S.point p ∈ (S.chart (ι i)).source := hm.sub i hi
  filter_upwards [S.open_window.mem_nhds hp,
    (S.point_hol hp).continuousAt.preimage_mem_nhds ((B.isOpen i).mem_nhds hi),
    S.index_change hp ha] with t ht hv he
  rw [local_eq hm hl ht (i := i) hv,localValue,factor,he]
  rfl

theorem action (hm : (S.system hu).Matches B ι) (hl : B.Linear)
    (hp : p ∈ S.window) (hq : q ∈ S.window) (h : S.Related p q) (hr : represented B p) :
    sectionValue B ι p = S.factor p q * sectionValue B ι q := by
  obtain ⟨i,hi⟩ := hr
  have he := (S.point_eq hp hq).mpr h
  have hj : S.point q ∈ B.domain i := he ▸ hi
  have ha : S.point q ∈ (S.chart (ι i)).source := hm.sub i hj
  rw [local_eq hm hl hp hi,local_eq hm hl hq hj,localValue,localValue,he,← mul_assoc,
    S.factor_mul hp (S.chart_window ha) h
      ((S.point_eq hq (S.chart_window ha)).mp (S.point_chart ha).symm)]

end Lift

end Data

end
end ANNS.ChapterIV.Suspension
