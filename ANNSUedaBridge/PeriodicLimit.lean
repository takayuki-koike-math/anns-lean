module

public import ANNSUedaBridge.DivergentFormal
public import ANNSUedaBridge.RadialSystem
public import ANNSUedaBridge.SequenceTransport

/-! # ANNS IV.1.44. Restriction compatibility of the elliptic tensor model and passage to germs. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

variable [Countable P.I] (v : BaseBasis P l)

variable (hm : 0 < m) (t : Trivializes P u m)
variable [CompactSpace X] [ConnectedSpace X]
variable (ord : addOrderOf (line P) = m) {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
open scoped TensorProduct

def periodic (v : BaseBasis P l) (hm : 0 < m) (t : Trivializes P u m)
    (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m) (k : Elliptic.CanonicalZero b)
    (i : ℕ) : (PowerGerm.discs hm).E i ≃L[ℂ] (system P).E i :=
  periodicIso P u (radial i) l v hm t h ord k

theorem periodic_move (i j : ℕ) (w : i ≤ j) (x : (PowerGerm.discs hm).E i) :
    (system P).move i j w (periodic P u l v hm t h ord k i x) =
      periodic P u l v hm t h ord k j ((PowerGerm.discs hm).move i j w x) := by
  exact cup_restrict P l _ (nested w) _ (baseProjection P l v.generator)
    (power_agrees P u (radial i) hm t (radial j) (nested w) x)

def seriesIso (v : BaseBasis P l) (hm : 0 < m) (t : Trivializes P u m)
    (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m) (k : Elliptic.CanonicalZero b) :
    PowerGerm.O hm ≃L[ℂ] Germ P :=
  Sequence.cofinalIso (A:=PowerGerm.discs hm) (B:=system P)
    (periodic P u l v hm t h ord k) (periodic_move P u h l v hm t ord k)

theorem seriesIso_apply (i : ℕ) (x : Space (PowerGerm.ball hm i)) :
    seriesIso P u l v hm t h ord k (PowerGerm.ofDisc hm i x) =
      germ P i (cup P l (stageDisc i) (baseProjection P l v.generator) (t.pull hm (radial i) x)) :=
  Sequence.cofinalIso_apply (A:=PowerGerm.discs hm) (B:=system P)
    (periodic P u l v hm t h ord k) (periodic_move P u h l v hm t ord k) i x

end LinearTube
end
end ANNS.ChapterIV.JetTopology
