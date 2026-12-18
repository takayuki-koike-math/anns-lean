module

public import Oka.ForsterLiftChart
public import Oka.AnalyticSpaceCoordinatesChart

/-! The local dimension hypothesis is the existence of closed chart embeddings with uniformly bounded ambient dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank SteinFactor
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {I : Type} [Fintype I] {V D : Opens (Coordinates.space I)}
variable {U Q : Opens X} {L : Opens V}

def ChartsLE (X : AnalyticSpace) (d : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Opens X), x ∈ U ∧
    ∃ (I : Type) (_ : Fintype I) (_ : Fintype.card I ≤ d) (V : Opens (Coordinates.space I))
      (j : OpenPart.space U ⟶ OpenPart.space V), ClosedImmersion j

theorem local_frame (H : IsStein X.A) (m : Coherent X.R M)
    (D : ChartsLE X d) (N : BoundedBy M n) (x : X) :
    ∃ F : Forster.Frame M n, x ∈ F.U ∧ Fintype.card F.I ≤ d ∧ F.Lifts := by
  obtain ⟨U,h,I,t,e,V,j,l⟩ := D x
  obtain ⟨s,g⟩ := at_point H m x (N x)
  let p : U := ⟨x,h⟩
  let Y := OpenPart.space V
  have b := Direct.spans j p s l g
  have a : Coherent Y.A.R (Direct.sheaf j M) := Direct.coherent j l m
  obtain ⟨L,k,w⟩ := solve_near (X := Y) (A := Y.A) (M := Direct.sheaf j M) Y.atlas Y.scalars a
    (Direct.send j ∘ s) (j.base p) b
  obtain ⟨F,hf,r,u⟩ := Direct.lift_chart j s p k w
  exact ⟨F,hf,r.le.trans e,u⟩
end Oka.Grauert.Forster
