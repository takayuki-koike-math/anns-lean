module

public import ANNSUedaBridge.PeriodicJets
public import ANNSUedaBridge.TorsionCompletion

/-! # ANNS IV.3.4. Finite order coefficient restrictions and density in the product. -/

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

theorem formula_288_dense :
    DenseRange (formula_288 P u l v hm t h ord k) := by
  apply (PowerGerm.dense hm).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨_,formula_288_apply P u h l v hm t ord k x⟩

/-- Projection onto the degree block 0,m,2m,...,m⌊μ/m⌋. -/
def block (v : BaseBasis P l) (hm : 0 < m) (t : Trivializes P u m)
    (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m) (k : Elliptic.CanonicalZero b)
    (μ : ℕ) : Germ P →L[ℂ] PowerGerm.Block m μ :=
  (PowerGerm.trim m μ).comp (formula_288 P u l v hm t h ord k)

theorem block_surjective (μ : ℕ) : Surjective (block P u l v hm t h ord k μ) := by
  intro y
  refine ⟨seriesIso P u l v hm t h ord k (PowerGerm.realize hm μ y),?_⟩
  rw [block,ContinuousLinearMap.comp_apply,formula_288_apply]
  exact PowerGerm.realizes hm μ y

theorem block_apply (i μ : ℕ) (x : HOne P (stageDisc i)) (n : Fin (μ/m+1)) :
    block P u l v hm t h ord k μ (germ P i x) n =
      v.basis (baseCoeff P u h (radial i) p l x
        (Overlap.untwisted_period (t.normalized p h) (dvd_mul_right (m:ℤ) (n.val:ℤ)))) :=
  formula_288_coefficient P u h p l v hm t ord k i x n.val

theorem all_blocks (x y : Germ P) :
    x = y ↔ ∀ μ,block P u l v hm t h ord k μ x = block P u l v hm t h ord k μ y := by
  refine ⟨fun e _ => congrArg _ e,fun H => (formula_288_proper P u h l v hm t ord k).1 ?_⟩
  funext n
  exact congrFun (H (m*n)) ⟨n,(PowerGerm.retained hm (m*n) n).mpr le_rfl⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
