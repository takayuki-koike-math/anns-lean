module

public import ANNSUedaBridge.OrderScale

/-! # ANNS IV.8.3. The sign of (312) in the fixed-frame cocycle and the normalized logarithm. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J : Type} {Ω : Set X} {n : ℕ} {A : System C J Ω}
namespace System
variable [T2Space X] (h : interior C = ∅)

variable (ho : A.Order (n+1)) (i j : J) (p : C)
    (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j)

theorem error_value_312 {f : Stalk p.val}
    (hf : A.Leading (i := i) (j := j) ⟨p.property,hi,hj⟩ (n+1) f) :
    (errorCycle h ho).val i j p hi hj =
      -Ideal.Quotient.mk _ (f * germ A.toCover i p.val hi ^ (n+1)) := by
  have q := A.formula_312 (i := i) (j := j) ⟨p.property,hi,hj⟩ h ho (Nat.succ_pos _) hf
  rw [errorCycle_value,q.1]
  abel

/-- Ueda's logarithmic convention for the specified frame. -/
def normalizedCycle (ho : A.Order (n+1)) :
    Cycle (degree C n) ((A.ueda h).patches C) :=
  (errorCycle h ho).transform _ (scale n (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
    (scale_section _ _)

theorem normalizedCycle_value :
    (normalizedCycle h ho).val i j p hi hj =
      Ideal.Quotient.mk _ (scalar p.val (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        A.logTransition (i := i) (j := j) ⟨p.property,hi,hj⟩ h ho (Nat.succ_pos _)) := by
  obtain ⟨f,hf⟩ := A.exists_leading (i := i) (j := j) ⟨p.property,hi,hj⟩ ho
  have q := A.formula_312 (i := i) (j := j) ⟨p.property,hi,hj⟩ h ho (Nat.succ_pos _) hf
  change Ideal.Quotient.mk _ (scalar p.val (2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
    (errorCycle h ho).val i j p hi hj = _
  rw [error_value_312 h ho i j p hi hj hf,mul_neg,q.2]

end System

end
end ANNS.ChapterIV.SmoothCurve
