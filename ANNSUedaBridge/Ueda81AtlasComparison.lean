module

public import ANNSUedaBridge.Ueda81AtlasFrames

/-! # ANNS IV.8.1. Equality of the class and of the two notions of lifting in coordinates. -/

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

open FlatData

variable [T2Space X] (hs : Smooth C) (hc : IsCompact C) (ho : A.Order (n+1))

theorem definingMap_class :
    (definingMap ho).ueda hs hc = (homCycle (empty hs hc) ho).cohomology :=
  (definingMap ho).ueda_eq hs hc (self_represents ho)

theorem definingMap_comparison :
    (definingMap ho).ueda hs hc = Graded.onH C n
      (Power.comparison A (empty hs hc) (ho.mono (Nat.succ_pos n)) n
        (uedaClass (empty hs hc) ho)) := by
  rw [definingMap_class,homCycle_class]

include hs hc in
theorem definingMap_lifts :
    (∃ G : (flatData (ho.mono (Nat.succ_pos n))).DefiningMap (n+1),
        G.hom ≫ down C (Nat.le_succ n) = (definingMap ho).hom) ↔ A.OneStep (n+1) :=
  (definingMap ho).lift_iff.symm.trans ((self_represents ho).lift_iff hs hc)

theorem definingMap_zero :
    (definingMap ho).ueda hs hc = 0 ↔ A.OneStep (n+1) :=
  ((definingMap ho).ueda_zero_iff hs hc).trans (definingMap_lifts hs hc ho)

end System

end
end ANNS.ChapterIV.SmoothCurve
