module

public import Oka.PrincipalPartsProfile
public import Oka.HilbertSamuelShape
public import Oka.AnalyticSpaceMinimalEmbedding

/-! Absolute and fibre Hilbert--Samuel functions are counts of lower diagrams with bounded numbers of variables and columns. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

open HilbertSamuel

theorem absolute_shape (m : Coherent X.R M) (p : embeddingDimension x ≤ d)
    (u : absoluteLength M x 0 ≤ k) :
    Realized d k (absoluteLength M x) := by
  let _ := Module.compHom (X.LocalRing x) (StalkModule.constants X.scalars x)
  let _ := StalkModule.structureAt X.scalars M x
  let _ := StalkModule.tower X.scalars M x
  have h : (maximal X.T x).spanFinrank ≤ d := by
    rw [StalkRing.maximal_eq X.T X.atlas x]
    exact p
  let _ : FiniteDimensional ℂ (G X.scalars M x ⧸ adic (maximal X.T x) (G X.scalars M x) 1) :=
    LocalRank.jet_finite X.T X.scalars M x X.atlas (RingHom.ext X.reduce_constant) m.1 1
  exact HilbertSamuel.shape (V := G X.scalars M x) (IsNoetherian.noetherian _) h u

theorem relative_shape (f : X ⟶ Y) (m : Coherent X.R M) (p : embeddingDimension x ≤ d)
    (u : relativeLength f M x 0 ≤ k) :
    Realized d k (relativeLength f M x) := by
  let F := closedFibre f (f.base x)
  let z := onFibre f (f.base x) x rfl
  have l : embeddingDimension z ≤ embeddingDimension x :=
    (F.immersion.unramified z).dimension_le
  exact absolute_shape (x := z) (coherent_pull F.inclusion m) (l.trans p) u
end Oka.Grauert.AnalyticSpace.PrincipalParts
