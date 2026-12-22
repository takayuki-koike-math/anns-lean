module

public import ANNSUedaBridge.HermanMotionReduction

/-! # ANNS III.3.11. Two open subdomains in an unwrapped cylinder. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def outerBands (d : ℝ) := {z : ℂ | |z.im| < d-4 ∨ d+4 < |z.im|}

def straightRegion (A d : ℝ) := {z : ℂ | -1/100 < z.re ∧ z.re-A < -1+1/100 ∧
  (z ∈ outerBands d ∨ z.re-A < -3)}

def crossingRegion (A d : ℝ) := {z : ℂ | -1-1/100 < z.re-A ∧ z.re-A < 1/100 ∧
  z ∈ outerBands d}

theorem outerBands_open (d : ℝ) : IsOpen (outerBands d) :=
  (isOpen_lt continuous_im.abs continuous_const).union (isOpen_lt continuous_const continuous_im.abs)

theorem straightRegion_open (A d : ℝ) : IsOpen (straightRegion A d) := by
  have k : Continuous (fun w : ℂ => w.re-A) := by fun_prop
  exact (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt k continuous_const).inter
    ((outerBands_open _).union (isOpen_lt k continuous_const)))

theorem crossingRegion_open (A d : ℝ) : IsOpen (crossingRegion A d) := by
  have k : Continuous (fun w : ℂ => w.re-A) := by fun_prop
  exact (isOpen_lt continuous_const k).inter ((isOpen_lt k continuous_const).inter
    (outerBands_open _))

theorem outerBands_near (h : z ∈ outerBands d) (l : ‖w-z‖ ≤ 1/1000) : crossBand d w := by
  have m := (abs_im_le_norm _).trans l
  rw [sub_im] at m
  rcases h with h|h
  · exact Or.inl (by linarith [abs_sub_abs_le_abs_sub w.im z.im])
  have b := abs_sub_abs_le_abs_sub z.im w.im
  rw [abs_sub_comm] at b
  exact Or.inr (by linarith)
end Herman
end
end ANNS.ChapterIII.Dynamics
