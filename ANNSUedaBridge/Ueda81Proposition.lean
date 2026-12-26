module

public import ANNSUedaBridge.Ueda81Independence
public import ANNSUedaBridge.Ueda81Discrepancy

/-! # ANNS IV.8.1. The obstruction for a specified system in codimension one. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

variable [T2Space X] (h : interior C = ∅) (ho : A.Order (n+1))

/-- A comparison of the two cohomology groups through the intrinsic
ideal layer. Its local-frame formula is given by Power.mult. -/
def identify (A : System C J Ω) (B : System C K Ψ)
    (h : interior C = ∅) (ha : A.Order 1) (hb : B.Order 1) (n : ℕ) :
    (Power.conormalPower A n).HOne ≃+ (Power.conormalPower B n).HOne :=
  (Power.comparison A h ha n).trans (Power.comparison B h hb n).symm

/-- The class on any refinement using new defining functions for the
same jet is the image of the original class under the canonical map. -/
theorem SameJet.class_eq (e : A.SameJet B ι (n+1)) :
    identify A B h (ho.mono (Nat.succ_pos n)) ((e.order ho).mono (Nat.succ_pos n)) n
      (uedaClass h ho) = uedaClass h (e.order ho) := by
  apply (Power.comparison B h ((e.order ho).mono (Nat.succ_pos n)) n).injective
  rw [identify,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,
    class_in_layer h ho,class_in_layer h (e.order ho),e.obstruction_eq h ho]

theorem class_zero_iff_step : uedaClass h ho = 0 ↔ A.OneStep (n+1) := by
  rw [class_sign,neg_eq_zero,conormalCycle_zero,lift_iff_step]

/-- Proposition IV.8.1 for a smooth compact curve in a complex surface.
The index µ is n+1. The cohomology group is derived sheaf cohomology
of the µ-th tensor power of the conormal bundle. -/
theorem proposition_8_1 (hs : Smooth C) (hc : IsCompact C) (ho : A.Order (n+1)) :
    ∃ u : (Power.conormalPower A n).HOne,
      u = (transverseCycle (empty hs hc) ho).cohomology ∧
      (u = 0 ↔ A.OneStep (n+1)) ∧
      ∀ {K : Type} {Ψ : Set X} (B : System C K Ψ) (ι : K → J)
        (e : A.SameJet B ι (n+1)),
        identify A B (empty hs hc) (ho.mono (Nat.succ_pos n))
          ((e.order ho).mono (Nat.succ_pos n)) n u =
            (transverseCycle (empty hs hc) (e.order ho)).cohomology := by
  exact ⟨uedaClass (empty hs hc) ho,rfl,class_zero_iff_step _ ho,
    fun _ _ e => e.class_eq _ ho⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
