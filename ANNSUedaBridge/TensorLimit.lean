module

public import ANNSUedaBridge.PeriodicLimit

/-! # ANNS IV.1.44. The restriction-compatible tensor product formula (279). -/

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

abbrev tensorGerm (B : ComplexGeometry.Atlas X) (hm : 0 < m) :=
  TensorOne.topology (BaseOne B) (PowerGerm.O hm)

/-- Formula (279) with the final topology on the germ of holomorphic functions. -/
def formula_279 (hm : 0 < m) (t : Trivializes P u m)
    (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m) (k : Elliptic.CanonicalZero b) :
    let _ := tensorGerm B hm
    (BaseOne B ⊗[ℂ] PowerGerm.O hm) ≃L[ℂ] Germ P := by
  let _ := tensorGerm B hm
  let w := (base_basis P l k).some
  exact (TensorOne.coordinate w.basis _).trans (seriesIso P u l w hm t h ord k)

theorem formula_279_pure (i : ℕ) (x : BaseOne B) (ψ : Space (PowerGerm.ball hm i)) :
    let _ := tensorGerm B hm
    formula_279 P u l hm t h ord k (x ⊗ₜ[ℂ] PowerGerm.ofDisc hm i ψ) =
      germ P i (cup P l (stageDisc i) x (t.pull hm (radial i) ψ)) := by
  let _ := tensorGerm B hm
  let w := (base_basis P l k).some
  change seriesIso P u l w hm t h ord k
    (TensorOne.coordinate w.basis _ (x ⊗ₜ[ℂ] PowerGerm.ofDisc hm i ψ)) = _
  rw [TensorOne.coordinate_pure,map_smul,seriesIso_apply,
    functionClass_cup P u (radial i) l w hm t x ψ,map_smul]
  rfl

theorem restrict_279 (i : ℕ) (x : BaseOne B) (ψ : Space (PowerGerm.ball hm i)) :
    let _ := tensorGerm B hm
    let _ := tensorTopology B (PowerGerm.ball hm i)
    let _ := oneTopology P (stageDisc i)
    formula_279 P u l hm t h ord k (x ⊗ₜ[ℂ] PowerGerm.ofDisc hm i ψ) =
      germ P i (equation_246 P u (radial i) l hm t h ord k (x ⊗ₜ[ℂ] ψ)) := by
  let _ := tensorGerm B hm
  let _ := tensorTopology B (PowerGerm.ball hm i)
  let _ := oneTopology P (stageDisc i)
  rw [formula_279_pure,equation_246_pure]

end LinearTube
end
end ANNS.ChapterIV.JetTopology
