module

public import ANNSUedaBridge.HermanMirrorLocal

/-! # ANNS III.3.11. Allowances for the change of real coordinates on a rectangle. -/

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
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T : CircleDeg1Liftˣ} {K : ℂ → ℂ}

def frame (r : ℝ) := {z : ℂ | -1/12 < z.re ∧ z.re-1 < 1/12 ∧ |z.im| < r+60}
def core (r : ℝ) := {z : ℂ | -1/16 < z.re ∧ z.re < 1+1/16 ∧ |z.im| < r+50}

theorem core_open (r : ℝ) : IsOpen (core r) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt continuous_im.abs continuous_const))

theorem frame_conj (h : z ∈ frame r) : conj z ∈ frame r := by
  simpa [frame] using h

structure Stitch (T : CircleDeg1Liftˣ) (U J F G : ℂ → ℂ) (r M : ℝ) : Prop where
  near : ∀ z, ‖J z-z‖ ≤ 1/20000
  mirror : ∀ z, J (conj z) = conj (J z)
  seam : ∀ y : ℝ, |y| < 1/12 → J (y+1) = scaled T U (J y)
  first : Source 1 M F
  second : Source 1 M G
  ratio : ∀ z ∈ frame r, LocalRatio (r+100) F G J z
  small : (r+100)*(8*M) ≤ 1/20000

theorem Stitch.maps (u : Stitch T U J F G r M) (p : UnitCorrection (r+100) M F G K)
    (h : z ∈ core r) : K z ∈ frame r := by
  have e := (p.near z).trans u.small
  have a := abs_le.mp ((abs_re_le_norm _).trans e)
  have b := abs_le.mp ((abs_im_le_norm _).trans e)
  rw [sub_re] at a
  rw [sub_im] at b
  exact ⟨by linarith [h.1],by linarith [h.2.1],
    abs_lt.mpr (by constructor <;> linarith [abs_lt.mp h.2.2])⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
