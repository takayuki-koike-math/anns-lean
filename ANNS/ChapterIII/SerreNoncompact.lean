module

public import ANNS.ChapterIII.SerreSixGeometric
public import ANNS.ChapterIII.SerreMetricExistence

/-! # ANNS III.2.132. Serre duality on an arbitrary pure-dimensional complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q)
    {p q k l n : ℕ} (a b : P.Display)

open MeasureTheory OneOne Bidegree.FiberHodge HodgeVolume Dolbeault
open Bidegree.WithFrame.Connection
variable {d : A.Pure n} (g : Fundamental.Metric d)
open DolbeaultQuotient ANNS.NonnegativeCohomology
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (C : Cover P) (D : Cover Q) (L : CompactExhaustion X)
variable (hp : p+k = n) (hq : q+l = n)

/-- Both strong duals, the quotient topologies and all six conditions, including
the zero-space convention in the last antiholomorphic degree. -/
def SerreDuality (p q k l : ℕ) : Prop :=
  ((Continuous (B.iota g C D L p q k l) ∧ Surjective (B.iota g C D L p q k l)) ∧
   (Continuous (B.iotaC g C D L p q k l) ∧ Surjective (B.iotaC g C D L p q k l))) ∧
  List.TFAE [
    IsTVSIso (B.iota g C D L p q k l),
    NextIso B g C D L p q k l,
    T2Space (C.topDol p (q+1)),
    T2Space (D.topDolC k l L),
    CurrentImage B D L d p q k l,
    TestImage B D L d p q k l]

include hp hq in
theorem serre_duality : SerreDuality B g C D L p q k l :=
  ⟨duality_surjections B g C D L hp hq,six_geometric B g C D L hp hq⟩

theorem theorem_2_132 (h : p ≤ n) (t : q ≤ n) :
    SerreDuality B g C D L p q (n-p) (n-q) :=
  serre_duality B g C D L (Nat.add_sub_of_le h) (Nat.add_sub_of_le t)

def baseMetric (d : A.Pure n) : Fundamental.Metric d := by
  let := d.charted
  let := ChartedSpace.locallyCompactSpace (H n) X
  exact Tangent.Hermitian.choose d

def baseExhaustion (d : A.Pure n) : CompactExhaustion X := by
  let := d.charted
  let := ChartedSpace.locallyCompactSpace (H n) X
  exact CompactExhaustion.choice X

omit [MeasurableSpace X] [BorelSpace X] in
theorem theorem_2_132_bundle (P : Presentation A V r) (d : A.Pure n) (h : p ≤ n) (t : q ≤ n) :
    letI := borel X
    letI : BorelSpace X := ⟨rfl⟩
    SerreDuality (Partners.evaluation P) (baseMetric d)
      (FormTopology.canonical P) (FormTopology.canonical (Dual.bundle P).data)
      (baseExhaustion d) p q (n-p) (n-q) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact theorem_2_132 (Partners.evaluation P) (baseMetric d) _ _ _ h t

end ANNS.ChapterIII.SupportDuality
