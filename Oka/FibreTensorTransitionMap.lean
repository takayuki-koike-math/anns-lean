module

public import Oka.FibreTensorTransition

/-! The decomposition of a transition passes to the actual cohomology maps in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint FlatLift
variable {Z : Type} [TopologicalSpace Z] {F U V G H : AbSheaf Z}
variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
variable {I K : Ideal R} {J L : Ideal S}
variable {q : ℕ} {D : Action R F q}
variable {x : F ⟶ U} {y : F ⟶ V} {d : U ⟶ V}
variable {u : BaseTensor.res φ (S ⧸ L) → (F ⟶ G)}
variable {v : BaseTensor.res φ (S ⧸ J) → (F ⟶ H)} {g : G ⟶ H}
variable (b : Factorization φ I J L)

theorem transition_cohomology {n : ℕ} (a : Fin n → (G ⟶ U)) (c : Fin n → (V ⟶ H))
    (e : ∑ i, a i ≫ d ≫ c i = g) (q : ℕ) (z : G.H q) :
    (∑ i, Sheaf.H.map (c i) q (Sheaf.H.map d q (Sheaf.H.map (a i) q z))) =
      Sheaf.H.map g q z := by
  let _ := AbPoint.coh_additive Z q
  rw [← e]
  have t := AbPoint.apply_sum (cohomology Z q) (fun i => a i ≫ d ≫ c i) z
  refine Eq.trans ?_ t.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_cohomology,Sheaf.H.map_comp_apply,Sheaf.H.map_comp_apply]
end Oka.Grauert.FibreTensor
