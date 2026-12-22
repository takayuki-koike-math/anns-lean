module

public import ANNSUedaBridge.JetComponents

/-! # ANNS IV.3.2. Every sequence has a unique formal class without convergence assumptions -/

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
    (compat : ∀ (N : ℕ) (x : G) (i : Fin (N+1)),D.read N x i = D.read i.val x (Fin.last i.val))

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include compat hr hc

theorem components_bijective : Bijective D.components := by
  constructor
  · intro u v h
    apply D.determined hr hc
    intro N
    funext i
    rw [D.coordinate_eq compat,D.coordinate_eq compat,h]
  · intro a
    have hit (N : ℕ) : ∃ x : G,∀ i ≤ N,D.read i x = fun k : Fin (i+1) => a k.val := by
      obtain ⟨x,hx⟩ := D.full N (fun k : Fin (N+1) => a k.val)
      refine ⟨x,fun i hi => ?_⟩
      funext k
      let j : Fin (N+1) := ⟨k.val,by omega⟩
      rw [compat]
      exact (compat N x j).symm.trans (congrFun hx j)
    obtain ⟨u,f⟩ := D.realize hr hc (fun n (i : Fin (n+1)) => a i.val) hit
    refine ⟨u,?_⟩
    funext i
    exact congrFun (f i) (Fin.last i)

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
