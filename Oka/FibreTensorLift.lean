module

public import Oka.FibreTensorCyclicMap
public import Oka.FlatLiftLine

/-! Lifting the coordinate maps of a finite-order factorization to genuine arrows of sheaves. -/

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

theorem input [Module.Finite R (BaseTensor.res φ (S ⧸ L))]
    (t : Stalks D u) (r : Reduction D I x) :
    ∃ a : Fin b.rank → (G ⟶ U),
      ∀ i s, u (FlatLift.project φ L s) ≫ a i = D.scalar (b.weight i s) ≫ x := by
  have w := cyclic_stalks I x r
  refine ⟨fun i => arrow t w (b.coord i),fun i s => ?_⟩
  exact arrow_comm t w (b.coord i) (FlatLift.project φ L s)

theorem output (t : Stalks D v) (r : Reduction D K y) (h : ∀ z ∈ K, φ z ∈ J) :
    ∃ a : Fin b.rank → (V ⟶ H),
      ∀ i, y ≫ a i = v (FlatLift.project φ J (b.coeff i)) := by
  have w := cyclic_stalks K y r
  refine ⟨fun i => arrow w t (line φ K J h (b.coeff i)),fun i => ?_⟩
  have e := arrow_comm w t (line φ K J h (b.coeff i)) 1
  rw [cyclic_one r,line_one] at e
  exact e
end Oka.Grauert.FibreTensor
