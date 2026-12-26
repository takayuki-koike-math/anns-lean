module

public import ANNSUedaBridge.Koike410PAnalyticOverlap

/-! # ANNS V.4.10. A divisor radius in affine and reciprocal coordinates -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

variable {t : D.Reduction}

def radius (P : Gauge t.unit) (z : Total D) : ℝ :=
  (coord D z).elim 0 (fun y => (Real.sqrt (1 + P.ψ y ^ 2))⁻¹)

theorem radius_infinity (P : Gauge t.unit) (x : X) :
    radius P (infinity D x) = 0 := rfl

theorem radius_embed (P : Gauge t.unit) (y : Y) :
    radius P (embed D y) = (Real.sqrt (1 + P.ψ y ^ 2))⁻¹ := rfl

theorem radius_positive (P : Gauge t.unit) (y : Y) :
    0 < radius P (embed D y) := by
  rw [radius_embed]
  positivity

theorem radius_zero (P : Gauge t.unit) (z : Total D) :
    radius P z = 0 ↔ z ∈ range (infinity D) := by
  constructor
  · intro h
    rcases dichotomy D z with ⟨y,rfl⟩|e
    · exact False.elim ((radius_positive P y).ne' h)
    · exact ⟨_,e⟩
  rintro ⟨x,rfl⟩
  exact radius_infinity P _

def scale (t : D.Reduction) (i : J) (a : X) : X → ℂ :=
  coeff (L := L) (t.d a) (D.d i)

theorem scale_ne {a : X} (h : x ∈ t.unit.U (i,a)) : scale t i a x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (invert (L := L) (t.d a) (D.d i) h.2 (D.within i h.1))

theorem scale_good {a : X} (h : x ∈ t.unit.U (i,a)) : A.Good (scale t i a) x :=
  (t.d a).coefficient_good (D.d i) 0 0 h.2 (D.within i h.1)

def vector (P : Gauge t.unit) (i : J) (a : X) (z : X × ℂ) : ℂ :=
  scale t i a z.1 + z.2 * P.h (i,a) z.1

def weight (P : Gauge t.unit) (i : J) (a : X) (z : X × ℂ) : ℝ :=
  ‖z.2‖ ^ 2 + ‖vector P i a z‖ ^ 2

def frameNorm (P : Gauge t.unit) (i : J) (a : X) (z : X × ℂ) : ℝ :=
  (Real.sqrt (weight P i a z))⁻¹

variable (P : Gauge t.unit) {a : X} {z : X × ℂ}

theorem weight_pos (h : z.1 ∈ t.unit.U (i,a)) : 0 < weight P i a z := by
  unfold weight
  by_cases hv : z.2 = 0
  · have hc : 0 < ‖scale t i a z.1‖ := norm_pos_iff.mpr (scale_ne h)
    rw [vector,hv,zero_mul,add_zero]
    positivity
  have hp := norm_pos_iff.mpr hv
  positivity

theorem frame_pos (h : z.1 ∈ t.unit.U (i,a)) : 0 < frameNorm P i a z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (weight_pos P h))

theorem frame_continuous (h : z.1 ∈ t.unit.U (i,a)) : ContinuousAt (frameNorm P i a) z := by
  have c : ContinuousAt (vector P i a) z :=
    ((scale_good h).continuousAt.comp continuousAt_fst).add
      (continuousAt_snd.mul ((P.prim.1 _ _ h).continuousAt.comp continuousAt_fst))
  have e : ContinuousAt (weight P i a) z :=
    (continuousAt_snd.norm.pow 2).add (c.norm.pow 2)
  exact e.sqrt.inv₀ (Real.sqrt_pos.mpr (weight_pos P h)).ne'

end Projective

end
end ANNS.ChapterV.Affine
