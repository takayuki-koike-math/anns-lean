module

public import ANNSUedaBridge.OrderCohomology

/-! # ANNS IV.8.3. The actual class in H¹ of the conormal tensor power in (312). -/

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

variable (ho : A.Order (n+1))

/-- Obstruction cycle in the conormal frame of (311), with no choice of leading term. -/
def conormalCycle (ho : A.Order (n+1)) :
    Cycle (Power.conormalPower A n) ((A.ueda h).patches C) :=
  Power.divide A h (ho.mono (Nat.succ_pos _)) (errorCycle h ho)

/-- IV.8.3, in the actual coefficient sheaf. Every lift f in (311) gives
the same coefficient -f on the reduced center. -/
theorem conormalCycle_value (i j : J) (p : C)
    (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j)
    {f : Stalk p.val} (hf : A.Leading (i := i) (j := j) ⟨p.property,hi,hj⟩ (n+1) f) :
    (conormalCycle h ho).val i j p hi hj ⟨i,hi⟩ = -Ideal.Quotient.mk _ f := by
  apply Power.mult_injective A p i hi h n
  have e := Power.divide_value A h (ho.mono (Nat.succ_pos _)) (errorCycle h ho) i j p hi hj i hi
  rw [error_value_312 h ho i j p hi hj hf] at e
  rw [map_neg,Power.mult_mk,mul_comm _ f]
  exact e

theorem conormalCycle_class :
    Power.comparison A h (ho.mono (Nat.succ_pos _)) n (conormalCycle h ho).cohomology =
      (orderFrame h ho).obs (orderFrame_generates h ho) A.covers := by
  change _ = uedaObs h ho
  rw [conormalCycle,Power.divide_class,AddEquiv.apply_symm_apply,uedaObs_eq]

theorem conormalCycle_zero : (conormalCycle h ho).cohomology = 0 ↔ (orderFrame h ho).Lifts := by
  rw [← (Power.comparison A h (ho.mono (Nat.succ_pos _)) n).injective.eq_iff,
    map_zero,conormalCycle_class h ho]
  exact uedaObs_zero h ho

end System

end
end ANNS.ChapterIV.SmoothCurve
