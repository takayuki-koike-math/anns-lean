module

public import ANNSUeda.ConormalFrame

/-! # ANNS IV.8.13. Identification of the ordinary normal bundle, including its sign. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

namespace System
variable {J : Type} {Ω : Set X} (A : System C J Ω)

abbrev normalCocycle : Flat.Cocycle (fun i => (Subtype.val : C → X) ⁻¹' A.domain i) :=
  A.center⁻¹

/-- A defining function generates the conormal. Its *dual* generates the normal. -/
theorem normal_eq (ha : A.Order 1) :
    normal hs hc =
      (Pic C).flat J A.domain A.isOpen A.covers (Flat.classOf _ A.normalCocycle) := by
  let F := (conormalFrame hs hc A ha).normalPresentation (Iso.refl _) (equations hs hc)
  exact ((Pic C).flat_represents J A.domain A.isOpen _ F).symm

variable {A}

theorem Order.unitary (ha : A.Order 1) : Unitary hs hc := by
  unfold Unitary
  rw [normal_eq hs hc A ha]
  exact (Pic C).flat_mem_unitary A.domain A.isOpen A.covers _

theorem Order.power_iff (ha : A.Order 1) (n : ℕ) :
    NormalPower hs hc n ↔ (Flat.classOf _ A.normalCocycle) ^ n = 1 := by
  let _ := (Pic C).group
  change normal hs hc ^ n = 1 ↔ _
  rw [normal_eq hs hc A ha,← map_pow]
  exact (Pic C).flat_eq_one_iff Ueda.Normalization.compactReducedNormRigidity_proved
    (hs.reduced hc.isClosed) hc A.domain A.isOpen A.covers _

theorem Order.torsion_iff (ha : A.Order 1) :
    Torsion hs hc ↔ IsOfFinOrder (Flat.classOf _ A.normalCocycle) := by
  rw [SmoothCurve.torsion_iff,isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun n => and_congr_right fun _ => ha.power_iff hs hc n

end System

theorem HasOrder.unitary (h : HasOrder C 1) : Unitary hs hc := by
  obtain ⟨_,_,_,ha⟩ := h
  exact ha.unitary hs hc

theorem InfiniteType.unitary (h : InfiniteType C) : Unitary hs hc :=
  HasOrder.unitary hs hc (h 0)

theorem FiniteType.unitary {m : ℕ} (h : FiniteType C m) : Unitary hs hc :=
  HasOrder.unitary hs hc (h.2.1.mono h.1)

end
end ANNS.ChapterIV.SmoothCurve
