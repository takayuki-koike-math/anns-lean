module

public import ANNSUedaBridge.FrameUnit

/-! # ANNS IV.8.7. Global lifting for the specified Ueda comparison. -/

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


open Line.GlobalJet
variable {J : Type} {Ω : Set X} {m n : ℕ} {A : System C J Ω}
namespace System
variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (h : interior C = ∅)
include hr hc

theorem sections_onto (ht : (A.ueda h).JetTrivial C n) :
    Surjective (down C (Nat.le_succ n)) ∧ Surjective (Line.unitRestriction C n) := by
  obtain ⟨_,_,B,hb⟩ := hasOrder_of_jet h ht
  exact ⟨onto B h hc hr hb (Nat.succ_pos _) (Nat.le_succ n),onto_units B h hc hr hb⟩

/-- Finite-order version of the assertion about frames. -/
theorem all_of_next (ht : (A.ueda h).JetTrivial C (n+1)) : (A.ueda h).FrameLift C n := by
  apply (Line.frameLift_iff A.covers ht).mpr
  obtain ⟨s,hs⟩ := ht
  exact (sections_onto hr hc h ⟨s.cut (Nat.le_succ n),s.cut_generates _ hs⟩).2

theorem every_of_formal (hf : (A.ueda h).formalClass A.covers = 1) :
    (A.ueda h).EveryFrameLifts C := by
  obtain ⟨s⟩ := (Line.formal_iff _ A.covers).mp hf
  have ht : ∀ n, (A.ueda h).JetTrivial C n := fun n => ⟨_,s.generates n⟩
  exact ⟨ht,fun n => all_of_next hr hc h (ht (n+1))⟩

theorem formal_onto (hf : (A.ueda h).formalClass A.covers = 1) (n : ℕ) :
    Surjective (project (E := ℂ × ℂ) C ⊤ n) ∧ Surjective (completionUnits C n) := by
  have hs := fun m => (sections_onto hr hc h ((every_of_formal hr hc h hf).1 m)).1
  exact ⟨onto_completion hs n,unit_completion_surj hs n⟩

/-- IV.8.7 on a compact reduced Cartier curve in a smooth surface.
The curve may be singular and need not be connected. -/
theorem proposition_8_7 (ha : A.Order 1) :
    ((∀ n,(A.ueda h).JetTrivial C n) ↔ (A.ueda h).formalClass A.covers = 1) ∧
    ((A.ueda h).formalClass A.covers = 1 ↔ (A.ueda h).EveryFrameLifts C) ∧
    ((A.ueda h).formalClass A.covers = 1 → ∀ n,
      Surjective (project (E := ℂ × ℂ) C ⊤ n) ∧ Surjective (completionUnits C n)) :=
  ⟨Line.proposition_6_7 hr hc ha _ A.covers,
    ⟨every_of_formal hr hc h,fun e => e.formal A.covers⟩,formal_onto hr hc h⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
