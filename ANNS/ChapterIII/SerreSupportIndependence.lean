module

public import ANNS.ChapterIII.SerreNoncompact
public import ANNS.ChapterIII.SerreIntrinsicIntegral

/-! # ANNS III.2.132. The support pairing is independent of the Hermitian metric and the covers -/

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

variable (G : Fundamental.Metric d) (C' : Cover P) (D' : Cover Q) (M : CompactExhaustion X)

theorem integrate_compact_metric (v : P.Form ⊤ p q) (w : compactA Q d k l) :
    B.integrate g w.val v = B.integrate G w.val v := by
  obtain ⟨K,hK,e⟩ := (tests_iff d _).mp w.property
  exact Hodge.integral_independent g G _ (B.carried w.val v (.inl e)) hK

theorem pairing_metric (v : Dol P p q) (w : Dolc Q d k l) :
    B.pairingSupport g p q k l v w = B.pairingSupport G p q k l v w := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact integrate_compact_metric B g G x.val y.val

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem algebraic_change (v : C.topDol p q) :
    C'.algebraic p q (C.compareCovers p q C' v) = C.algebraic p q v := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem algebraicC_change (w : D.topDolC k l L) :
    D'.algebraicC k l M d (D.compareLF k l L D' M w) = D.algebraicC k l L d w := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rfl

theorem iota_change (v : C.topDol p q) (w : D.topDolC k l L) :
    B.iota G C' D' M p q k l (D.compareLF k l L D' M w) (C.compareCovers p q C' v) =
      B.iota g C D L p q k l w v := by
  rw [B.iota_apply,B.iota_apply,algebraic_change,algebraicC_change]
  exact pairing_metric B G g _ _

theorem iotaC_change (v : C.topDol p q) (w : D.topDolC k l L) :
    B.iotaC G C' D' M p q k l (C.compareCovers p q C' v) (D.compareLF k l L D' M w) =
      B.iotaC g C D L p q k l v w :=
  iota_change B g C D L G C' D' M v w

end ANNS.ChapterIII.SupportDuality
