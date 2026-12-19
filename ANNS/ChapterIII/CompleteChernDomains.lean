module

public import ANNS.ChapterIII.CompleteGreen
public import ANNS.ChapterIII.SolveDolbeaultUniform
public import ANNS.ChapterIII.SolveDolbeaultWeighted

/-! # ANNS III.2.107. Equality of the maximal and minimal domains and simultaneous smooth approximation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart WithLp

variable {g h} {l : ℕ}

/-- On a complete Hermitian manifold, no Kähler condition is needed for
identification of the two adjoints, for either part of the connection. -/
theorem chern_adjoint (T : ChernPart g h p q k l) (hc : g.Complete) :
    T.toPair.maximal.adjoint = T.toPair.dual.maximal :=
  (T.green_D hc).adjoint (embed_dense g h p q) (embed_dense g h k l)

theorem chern_graph (T : ChernPart g h p q k l) (hc : g.Complete)
    (u : L2Forms g h p q) (v : L2Forms g h k l) :
    (u,v) ∈ T.toPair.maximal.graph ↔ toLp 2 (u,v) ∈ T.toPair.minimal :=
  (T.toPair.maximal_graph (embed_dense g h k l) u v).trans
    ⟨fun hv ↦ (T.green_D hc).member hv,fun hv ↦ T.toPair.minimal_weak hv⟩

theorem chern_adjoint_graph (T : ChernPart g h p q k l) (hc : g.Complete)
    (v : L2Forms g h k l) (u : L2Forms g h p q) :
    (v,u) ∈ T.toPair.maximal.adjoint.graph ↔ toLp 2 (v,u) ∈ T.toPair.dual.minimal := by
  rw [chern_adjoint T hc,T.toPair.dual.maximal_graph (embed_dense g h p q)]
  exact ⟨fun hv ↦ (T.green_B hc).member hv,fun hv ↦ T.toPair.dual.minimal_weak hv⟩

theorem chern_joint (S : ChernPart g h k l p q) {i j : ℕ} (T : ChernPart g h p q i j)
    (hc : g.Complete) : Joint S.toPair T.toPair :=
  Friedrichs.green_joint S.toPair T.toPair rfl (T.green_both S hc)

variable (g h)

theorem core_of_complete (hc : g.Complete) (p q : ℕ) : Core g h p q :=
  chern_joint (antiholomorphic g h p q) (antiholomorphic g h p (q+1)) hc

theorem adjoint_of_complete (hc : g.Complete) (p q : ℕ) :
    (dolbeault g h p q).adjoint = (dolbeaultPair g h p q).dual.maximal :=
  chern_adjoint (antiholomorphic g h p q) hc

def chernHol (p q : ℕ) := (ChernPart.holomorphic g h p q).toPair.maximal

theorem hol_adjoint_of_complete (hc : g.Complete) (p q : ℕ) :
    (chernHol g h p q).adjoint = (ChernPart.holomorphic g h p q).toPair.dual.maximal :=
  chern_adjoint (ChernPart.holomorphic g h p q) hc

theorem hol_core_of_complete (hc : g.Complete) (p q : ℕ) :
    Joint (ChernPart.holomorphic g h p q).toPair (ChernPart.holomorphic g h (p+1) q).toPair :=
  chern_joint (ChernPart.holomorphic g h p q) (ChernPart.holomorphic g h (p+1) q) hc

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
