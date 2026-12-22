module

public import ANNS.ChapterIII.CupSample
public import ANNS.ChapterIII.CupRetractSimplex

/-! # Geometric properties of active site tuples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace SmoothRetract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E)
    {δ t : ℝ} (B : Sample (range R.emb) (2*n) δ t)

def ActiveTuple (v : Fin (2*n+1) → E) : Prop :=
  Injective v ∧ ∃ x ∈ range R.emb, ∀ j, B.Active x (v j)

def AllSigned : Prop :=
  ∀ v, R.ActiveTuple B v → ∃ o : ℤ, (o = 1 ∨ o = -1) ∧
    TopParameters.Signed A (R.param (B.f ∘ v)) o

def AllInjective : Prop :=
  ∀ v, R.ActiveTuple B v → InjOn (R.param (B.f ∘ v)) (simplex (2*n))

def AllDisjoint : Prop :=
  ∀ u v, R.ActiveTuple B u → R.ActiveTuple B v → range u ≠ range v →
    Disjoint (R.param (B.f ∘ u) '' interior (simplex (2*n)))
      (R.param (B.f ∘ v) '' interior (simplex (2*n)))

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
