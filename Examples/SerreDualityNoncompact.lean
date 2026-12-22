import ANNS.ChapterIII.SerreDualityNoncompact

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.SupportDuality
open scoped Classical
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


example [SecondCountableTopology X] (P : Presentation A V r) (d : A.Pure n)
    (h : p ≤ n) (t : q ≤ n) :
    letI := d.charted
    letI := ChartedSpace.locallyCompactSpace (H n) X
    letI := borel X
    letI : BorelSpace X := ⟨rfl⟩
    SerreDuality (Partners.evaluation P) (baseMetric d)
      (FormTopology.canonical P) (FormTopology.canonical (Dual.bundle P).data)
      (baseExhaustion d) p q (n-p) (n-q) :=
  theorem_2_132_manifold P d h t

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (C : Cover P) (D : Cover Q) (L : CompactExhaustion X)
    (C' : Cover P) (D' : Cover Q) (M : CompactExhaustion X)

example (G : Fundamental.Metric d) (v : C.topDol p q) (w : D.topDolC k l L) :
    B.iota G C' D' M p q k l (D.compareLF k l L D' M w) (C.compareCovers p q C' v) =
      B.iota g C D L p q k l w v :=
  iota_change B g C D L G C' D' M v w

example (hp : p+k = n) (hq : q+l = n) (T : P.CurrentForm ⊤ p q) (v : D.LF k l L) :
    currentOnLF B D' M T d k l (D.changeLF k l L D' M v) = currentOnLF B D L T d k l v :=
  currentOnLF_change B D L d hp hq D' M T v



end ANNS.ChapterIII.SupportDuality

namespace ANNS.ChapterIII.SupportDuality
open scoped Classical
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

example (h : p ≤ n) (t : q ≤ n) : SerreDuality B g C D L p q (n-p) (n-q) :=
  theorem_2_132 B g C D L h t

example (h : p ≤ n) (t : q ≤ n) :
    letI := borel X
    letI : BorelSpace X := ⟨rfl⟩
    SerreDuality (Partners.evaluation P) (baseMetric d)
      (FormTopology.canonical P) (FormTopology.canonical (Dual.bundle P).data)
      (baseExhaustion d) p q (n-p) (n-q) :=
  theorem_2_132_bundle P d h t

example (h : q+(l+1) = n) :
    List.TFAE [
      IsTVSIso (B.iota g C D L p q k (l+1)),
      IsTVSIso (B.iotaC g C D L p (q+1) k l),
      T2Space (C.topDol p (q+1)),
      T2Space (D.topDolC k (l+1) L),
      ∀ T : P.CurrentForm ⊤ p (q+1), (∃ S, P.currentDbar ⊤ p q S = T) ↔
        ∀ η : D.LF k l L, D.dCompact k L l η = 0 → currentOnLF B D L T d k l η = 0,
      ∀ η : D.LF k (l+1) L, (∃ ξ, D.dCompact k L l ξ = η) ↔
        ∀ T : P.CurrentForm ⊤ p q, P.currentDbar ⊤ p q T = 0 →
          currentOnLF B D L T d k (l+1) η = 0] :=
  (serre_duality B g C D L hp h).2

example : IsTVSIso (B.iota g C D L p n k 0) :=
  (duality_last B g C D L hp).1

example : TestImage B D L d p n k 0 :=
  (testImage_iff B D L d hp (Nat.add_zero n)).mpr (duality_last B g C D L hp).2.2.2



end ANNS.ChapterIII.SupportDuality
