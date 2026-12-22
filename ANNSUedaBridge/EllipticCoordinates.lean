module

public import ANNSUedaBridge.FiniteCoordinates
public import ANNSUedaBridge.EllipticBlocks

/-! # ANNS IV.3.4. The finite H¹ charts of Example IV.3.4 -/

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
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b)
variable (v : BaseBasis P l) {m : ℕ} (hm : 0 < m) (t : Trivializes P u m)
    (ord : addOrderOf (line P) = m)

open JetSystem

def periodicChart (p : Represents P a) (v : BaseBasis P l)
    (hm : 0 < m) (t : Trivializes P u m) (ord : addOrderOf (line P) = m) :
    let _ := charted P b
    let _ := manifold P b
    JetChart (center V) (Germ P) (PowerGerm.Block m) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact {
    analytic := (cohomology P b h l).toLinearMap
    read := fun n => (block P u l v hm t h ord k n).toLinearMap
    onto := truncate_surjective P b h l
    full := block_surjective P u h l v hm t ord k
    detects := periodic_jet P b h l u p k v hm t ord }

def constantChart (hn : ¬ IsOfFinAddOrder (line P)) :
    let _ := charted P b
    let _ := manifold P b
    JetChart (center V) (Germ P) (fun _ => ℂ) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  refine {
    analytic := (cohomology P b h l).toLinearMap
    read := fun _ => v.basis.toLinearMap.comp (zeroTerm P u h p l)
    onto := truncate_surjective P b h l
    full := fun _ => v.basis.surjective.comp (LinearTube.split P u h p l k).2.1
    detects := fun n y => ?_ }
  exact (nonperiodic_jet P b h l u p k hn n y).trans
    (map_eq_zero_iff v.basis v.basis.injective).symm

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
