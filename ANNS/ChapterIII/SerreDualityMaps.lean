module

public import ANNS.ChapterIII.SerreCurrentBijections
public import ANNS.ChapterIII.SerreSixFromCurrents
public import ANNS.ChapterIII.SerreTopEndpoint

/-! # ANNS III.2.132. Both natural continuous surjections and the six conditions in dual form -/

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

include hp hq in
theorem duality_surjections :
    (Continuous (B.iota g C D L p q k l) ∧ Surjective (B.iota g C D L p q k l)) ∧
    (Continuous (B.iotaC g C D L p q k l) ∧ Surjective (B.iotaC g C D L p q k l)) :=
  ⟨⟨continuous_iota B g C D L p q k l,
      B.iota_surjective g C D L (supportedCurrent_bijective B L g hp hq C).2⟩,
    ⟨B.continuous_iotaC g C D L p q k l,
      B.iotaC_surjective g C D L (ordinaryCurrent_bijective B D L g hp hq).2⟩⟩

include hp hq in
theorem duality_open :
    IsOpenMap (B.iota g C D L p q k l) ∧ IsOpenMap (B.iotaC g C D L p q k l) := by
  have h := duality_surjections B g C D L hp hq
  exact iota_open B g C D L p q k l h.1.2 h.2.2

include hp in
theorem duality_six (e : q+(l+1) = n) :
    List.TFAE [
      IsTVSIso (B.iota g C D L p q k (l+1)),
      IsTVSIso (B.iotaC g C D L p (q+1) k l),
      T2Space (C.topDol p (q+1)),
      T2Space (D.topDolC k (l+1) L),
      ExactTranspose (D.dCompact k L) l,
      ExactPrimal (D.dCompact k L) (D.sqCompact k L) (l+1)] := by
  have h : q+1+l = n := by rw [Nat.add_assoc,Nat.add_comm 1]; exact e
  exact six_of_currents B g C D L p q k l
    (supportedCurrent_bijective B L g hp e C)
    (ordinaryCurrent_bijective B D L g hp e).2
    (supportedCurrent_bijective B L g hp h C).2
    (ordinaryCurrent_bijective B D L g hp h)

include hp in
theorem duality_last :
    IsTVSIso (B.iota g C D L p n k 0) ∧
    T2Space (C.topDol p (n+1)) ∧ T2Space (D.topDolC k 0 L) ∧
    ExactPrimal (D.dCompact k L) (D.sqCompact k L) 0 := by
  have t := B.iota_top g C D L (supportedCurrent_bijective B L g hp (Nat.add_zero n) C)
  exact ⟨(tvs_iff _ (continuous_iota B g C D L p n k 0)
    (fun _ => (duality_open B g C D L hp (Nat.add_zero n)).1)).mpr t.1,t.2⟩

end ANNS.ChapterIII.SupportDuality
