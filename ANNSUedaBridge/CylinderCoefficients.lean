module

public import ANNSUedaBridge.CylinderMask

/-! # ANNS III.3.12. The two coefficients of the seam correction. -/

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
open scoped ContDiff
open Complex


def piece (A : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) := periodize A (localized f F)

theorem piece_left (p : Patch M (localized f F)) (hA : 1 ≤ A)
    (hl : -1/12 < z.re) (hr : z.re - A ≤ -1/2)
    (ho : ∀ x, -1/12 < x → f x = 0) : piece A f F z = 0 := by
  unfold piece
  rw [p.eq hA (by constructor <;> linarith),localized,ho _ hl,zero_mul]

theorem piece_right (p : Patch M (localized f F)) (hA : 1 ≤ A)
    (hl : -1/2 < z.re - A) (hr : z.re - A < 1/12) :
    piece A f F z = f (z.re-A) * masked F z.im (z.re-A) :=
  p.shift hA (by constructor <;> linarith)

theorem slopeCut_off (x : ℝ) (hx : -1/12 < x) : slopeCut x = 0 := by
  simp [slopeCut,rise_deriv_right (x := x) (by linarith)]

theorem valueCut_off (x : ℝ) (hx : -1/12 < x) : valueCut x = 0 := by
  simp [-one_div,valueCut,rise_right (show -3/10 ≤ x-1/5 by linarith)]

/-- The local coefficient before the change to isothermal coordinates.
The second piece changes the denominator only. -/
def numerator (A : ℝ) (F : ℂ → ℂ) := piece A slopeCut F
def denominator (A : ℝ) (F : ℂ → ℂ) := numerator A F + piece A valueCut (deriv F)

structure Seams (A M : ℝ) (F : ℂ → ℂ) : Prop where
  long : 1 ≤ A
  top : Patch M (localized slopeCut F)
  bot : Patch M (localized valueCut (deriv F))

theorem Seams.sources (d : Seams A M F) :
    Source A (32*M) (numerator A F) ∧ Source A (32*M) (denominator A F) := by
  have h := d.top.source d.long
  have e := d.bot.source d.long
  exact ⟨h.weaken (by linarith [d.top.nonneg]),(h.add e).weaken (by linarith)⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
