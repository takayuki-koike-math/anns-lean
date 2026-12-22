module

public import ANNSUedaBridge.HermanAngleUpdate

/-! # ANNS III.3.11. A rectangle in the physical and cylindrical coordinates. -/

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
def physicalAngle (A d : ℝ) (J : ℂ → ℂ) (z : ℂ) := discAngle A d (invFun J z)

def centralWindow (A : ℝ) : Set ℂ :=
  ({z : ℂ | -1/100 ≤ z.re} ∩ {z : ℂ | z.re ≤ A+1/100}) ∩ band 3

theorem window_convex (A : ℝ) : Convex ℝ (centralWindow A) :=
  ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter (band_convex _)

theorem window_axis (i : z ∈ centralWindow A) : (z.re:ℂ) ∈ centralWindow A :=
  ⟨i.1,real_mem (by norm_num) _⟩

theorem Spacious.window_interior (a : Spacious A d r) (i : z ∈ centralWindow A) :
    z ∈ wallInterior A d := by
  change z.re ∈ Icc (-1/100) (A+1/100) ∧ |z.im| ≤ 3 at i
  exact ⟨by linarith [i.1.1],by linarith [i.1.2],Or.inl (by linarith [i.2,a.tall])⟩

theorem small_window (i : z.re ∈ Icc (-1/1000) (A+1/1000)) (h : z ∈ band 2) :
    z ∈ centralWindow A :=
  ⟨⟨show -1/100 ≤ z.re by linarith [i.1],show z.re ≤ A+1/100 by linarith [i.2]⟩,
    band_mono (by norm_num) h⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
