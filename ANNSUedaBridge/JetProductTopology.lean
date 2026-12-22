module

public import ANNSUedaBridge.JetProductRange

/-! # ANNS IV.3.2. Homeomorphism with the product of the variable coefficient groups -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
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

variable (D : JetChart C G (fun N => ∀ i : Fin (N+1),W i.val))
variable [T2Space X]
variable [∀ n,TopologicalSpace (W n)] [∀ n,IsTopologicalAddGroup (W n)]
    [∀ n,ContinuousSMul ℂ (W n)] [∀ n,T2Space (W n)]

def componentsIso
    (compat : ∀ (N : ℕ) (x : G) (i : Fin (N+1)),D.read N x i = D.read i.val x (Fin.last i.val))
    (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    let _ := projectiveUniform hr hc
    (completed C).HOne ≃L[ℂ] (∀ n, W n) := by
  let _ := projectiveUniform hr hc
  let e := LinearEquiv.ofBijective D.components (D.components_bijective compat hr hc)
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_pi
    intro i
    exact (continuous_apply (Fin.last i)).comp
      ((D.continuous_iff hr hc id).mp continuous_id i)
  · apply (D.continuous_iff hr hc e.symm).mpr
    intro N
    apply continuous_pi
    intro i
    refine (continuous_apply i.val).congr fun a => ?_
    exact (congrFun (e.apply_symm_apply a).symm i.val).trans
      (D.coordinate_eq compat (e.symm a) N i).symm

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
