module

public import ANNSUedaBridge.CoordinateRealization
public import ANNSUedaBridge.CoordinateTopology

/-! # ANNS IV.3.2. An inverse system of initial segments of a family of coefficient spaces -/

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

def components : (completed C).HOne →ₗ[ℂ] (∀ n,W n) :=
  LinearMap.pi fun n => (LinearMap.proj (Fin.last n)).comp (D.coordinate n)

theorem components_formal (x : G) (n : ℕ) :
    D.components (D.formal x) n = D.read n x (Fin.last n) := by
  change D.coordinate n (D.formal x) (Fin.last n) = _
  rw [D.coordinate_formal]

include compat in
theorem coordinate_eq (u : (completed C).HOne) (N : ℕ) (i : Fin (N+1)) :
    D.coordinate N u i = D.components u i.val := by
  obtain ⟨x,hx⟩ := D.represent N u
  change D.coordinate N u i = D.coordinate i.val u (Fin.last i.val)
  rw [hx N le_rfl,hx i.val (Nat.le_of_lt_succ i.isLt)]
  exact compat N x i

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
