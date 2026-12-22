module

public import ANNSUedaBridge.FiniteCoordinates
public import ANNSUedaBridge.JetLimitTopology

/-! # ANNS IV.3.4. A continuity criterion independent of the finite coordinates -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem


variable {G : Type} [AddCommGroup G] [Module ℂ G] {W : ℕ → Type}
    [∀ n,AddCommGroup (W n)] [∀ n, Module ℂ (W n)]

namespace JetChart
variable (D : JetChart C G W)
variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
variable [∀ n,TopologicalSpace (W n)] [∀ n,IsTopologicalAddGroup (W n)]
    [∀ n,ContinuousSMul ℂ (W n)] [∀ n,T2Space (W n)]
include hr hc

theorem continuous_iff {Y : Type} [TopologicalSpace Y] (f : Y → (completed C).HOne) :
    let _ := projectiveUniform hr hc
    Continuous f ↔ ∀ n,Continuous fun y => D.coordinate n (f y) := by
  let _ := projectiveUniform hr hc
  let t := fun n => ((Panels.coordinates hr hc n).symm.trans (D.finite n)).toContinuousLinearEquiv
  have ht (n : ℕ) (y : Y) : t n (embed hr hc (f y) n) = D.coordinate n (f y) :=
    congrArg (D.finite n) ((Panels.coordinates hr hc n).symm_apply_apply _)
  refine (induced hr hc).continuous_iff.trans ?_
  constructor
  · intro h n
    exact ((t n).continuous.comp ((continuous_apply n).comp h)).congr (ht n)
  · intro h
    apply continuous_pi
    intro n
    refine ((t n).symm.continuous.comp (h n)).congr fun y => ?_
    exact (t n).symm_apply_eq.mpr (ht n y).symm

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
