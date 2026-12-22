module

public import ANNSUedaBridge.FiniteCoordinates
public import ANNSUedaBridge.CompletedRealization

/-! # ANNS IV.3.4. Formal realization of all finitely realizable data -/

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
include hr hc

theorem determined {x y : (completed C).HOne}
    (e : ∀ n,D.coordinate n x = D.coordinate n y) : x = y :=
  coefficient_injective hr hc (funext fun n => (D.finite n).injective (e n))

/-- Arbitrary compatible data can be prescribed. The analytic lifts may
depend on the order, so convergence of one infinite series is not assumed. -/
theorem realize (a : ∀ n,W n) (h : ∀ n,∃ x : G,∀ i ≤ n,D.read i x = a i) :
    ∃ u : (completed C).HOne,∀ n,D.coordinate n u = a n := by
  let b := fun n => (D.finite n).symm (a n)
  have step (n : ℕ) : transition C (Nat.le_succ n) (b (n+1)) = b n := by
    obtain ⟨x,hx⟩ := h (n+1)
    have t (i : ℕ) (hi : i ≤ n+1) : b i = coefficient C i (D.formal x) :=
      (D.finite i).injective (((D.finite i).apply_symm_apply (a i)).trans
        ((hx i hi).symm.trans (D.coordinate_formal i x).symm))
    rw [t _ le_rfl,t _ (Nat.le_succ n),transition_coefficient]
  obtain ⟨u,hu⟩ := coefficient_surjectivity hr hc b step
  refine ⟨u,fun n => ?_⟩
  change D.finite n (coefficient C n u) = _
  rw [hu]
  exact (D.finite n).apply_symm_apply _

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
