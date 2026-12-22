module

public import ANNSUedaBridge.JetLiftLogarithm

/-! # ANNS IV.8.3. Formula (312) with the normalization of IV.6.10. -/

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

variable {J K : Type} {Ω Ψ : Set X} {m n : ℕ}
variable {A : System C J Ω} {B : System C K Ψ}
namespace System

variable [T2Space X] (A) {i j : J} {x : X} (hx : x ∈ C ∩ (A.domain i ∩ A.domain j))
  (h : interior C = ∅) (ho : A.Order m) (hm : 0 < m)

/-- The branch with logarithm zero at the center. -/
def logTransition (ho : A.Order m) (hm : 0 < m) : Stalk x :=
  NormalLog.compose ((A.isOpen i).inter (A.isOpen j)) hx.2 ((A.ueda h).hol i j)
    ((A.order_iff_on_center h).mp (ho.mono hm) i j x hx)
    (analyticAt_clog Complex.one_mem_slitPlane)

theorem log_remainder :
    A.logTransition hx h ho hm - (A.pGerm h i j x hx.2 - 1) ∈ ideal C x ^ (m+1) := by
  rw [show A.logTransition hx h ho hm - (A.pGerm h i j x hx.2 - 1) =
      (A.pGerm h i j x hx.2 - 1)^2 * _ from
    NormalLog.remainder ((A.isOpen i).inter (A.isOpen j)) hx.2 ((A.ueda h).hol i j)
      ((A.order_iff_on_center h).mp (ho.mono hm) i j x hx)]
  apply Ideal.mul_mem_right
  have e := Ideal.pow_mem_pow (A.comparison_vanishes hx h ho) 2
  rw [← pow_mul] at e
  exact Ideal.pow_le_pow_right (by omega : m+1 ≤ m*2) e

theorem logarithm_312 {f : Stalk x} (hf : A.Leading hx m f) :
    A.logTransition hx h ho hm - (-(f * germ A.toCover i x hx.2.1 ^ m)) ∈
      ideal C x ^ (m+1) := by
  have he := (ideal C x ^ (m+1)).add_mem (A.log_remainder hx h ho hm)
    (A.reciprocal_312 hx h ho hm hf)
  convert he using 1
  ring

/-- The two congruences in (312), with the convention 1/(2πi) on the logarithm. -/
theorem formula_312 {f : Stalk x} (hf : A.Leading hx m f) :
    let a := f * germ A.toCover i x hx.2.1 ^ m
    let t := scalar x (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    let q := Ideal.Quotient.mk (ideal C x ^ (m+1))
    q (A.pGerm h i j x hx.2) = 1 - q a ∧
      q (t * A.logTransition hx h ho hm) = -(q t * q a) := by
  intro a t q
  have e : q (A.pGerm h i j x hx.2) = q (1-a) :=
    Ideal.Quotient.eq.mpr (A.reciprocal_312 hx h ho hm hf)
  have k : q (A.logTransition hx h ho hm) = q (-a) :=
    Ideal.Quotient.eq.mpr (A.logarithm_312 hx h ho hm hf)
  rw [e,map_sub,map_one,map_mul q t,k,map_neg,mul_neg]
  exact ⟨rfl,rfl⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
