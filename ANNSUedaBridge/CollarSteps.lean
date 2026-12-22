module

public import ANNSUedaBridge.CollarSecondLimit

/-! # ANNS III.3.12. Translation by minus one in the two charts. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}


/-- We avoid a bounded box around the exceptional seam. -/
def Allowed (A : ℝ) (z : ℂ) : Prop :=
  -1/32 < z.re ∧ z.re-A < 1/32 ∧ (3 < |z.im| ∨ (3 < z.re ∧ z.re-A < -3))

theorem allowed_open (A : ℝ) : IsOpen {z | Allowed A z} :=
  (isOpen_lt continuous_const continuous_re).inter <|
    (isOpen_lt (continuous_re.sub continuous_const) continuous_const).inter <|
    (isOpen_lt continuous_const continuous_im.abs).union <|
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt (continuous_re.sub continuous_const) continuous_const)

theorem Collar.high_step (d : Collar A F J) (a : Allowed A z) (hy : 3 < |z.im|) :
    Buffer (second A F J) (z-1) ∧ DifferentiableAt ℂ (second A F J) z := by
  obtain ⟨hl,hr,_⟩ := a
  have ht := d.long
  constructor
  · apply d.second_buffer
    · simp only [sub_re,one_re]; linarith
    · simp only [sub_re,one_re]; linarith
    · simpa
  exact d.second_reg (by linarith) (by linarith) (by linarith)

theorem Collar.middle_step (d : Collar A F J) (hl : 3 < z.re) (hr : z.re-A < -3) :
    Buffer J (z-1) ∧ DifferentiableAt ℂ J z := by
  constructor
  · apply d.buffer
    · simp only [sub_re,one_re]; linarith
    · simp only [sub_re,one_re]; linarith
    · right; simp only [sub_re,one_re]; linarith
  exact d.reg z (by linarith) (by linarith) (.inr (.inr (by linarith)))

def slide (A : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  if 3 < |z.im| then backstep (second A F J) z else backstep J z

theorem Collar.slide_near (d : Collar A F J) (a : Allowed A z) :
    ‖slide A F J z - (z-1)‖ ≤ 1/5000 := by
  rw [slide]
  split
  next hy => exact (d.high_step a hy).1.step.2.1
  next hy =>
    obtain ⟨hl,hr⟩ := a.2.2.resolve_left hy
    exact (d.middle_step hl hr).1.step.2.1

end Renormalization
end
end ANNS.ChapterIII.Dynamics
