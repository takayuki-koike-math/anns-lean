module

public import ANNS.ChapterIII.FlatHodgeFiltration
public import ANNS.ChapterIII.DolbeaultWeights

/-! # ANNS III.2.126. Sheaves of total forms, assembled from bidegrees -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


def presheaf (P : Presentation A V r) (k : ℕ) : LinearOpenPresheaf.{0,0} X where
  obj U := ModuleCat.of ℂ (Pieces P U k)
  restriction _ _ i := LinearMap.pi fun j : Fin (k+1) ↦
    (P.restrictForm j.val (k-j.val) i).comp (LinearMap.proj j)
  restriction_refl _ _ := rfl
  restriction_comp _ _ _ _ _ _ := rfl

theorem glues (P : Presentation A V r) (k : ℕ) :
    LocalDeRham.Glues (X := TopCat.of X) (presheaf P k) := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q s h
  change ∀ i, Pieces P (Q i) k at s
  have hg (j : Fin (k+1)) := Form.glue Q (fun i ↦ s i j)
    (show Form.Agrees Q (fun i ↦ s i j) from fun i t ↦ congrFun (h i t) j)
  choose v hv using fun j ↦ (hg j).exists
  refine ⟨v,fun i ↦ funext fun j ↦ hv j i,?_⟩
  intro w hw
  exact funext fun j ↦ (hg j).unique (fun i ↦ congrFun (hw i) j) (hv j)

def weight (P : Presentation A V r) (b : A.Pure n) (k : ℕ) :
    letI := b.charted
    LocalDeRham.Weights (H n) (X := TopCat.of X) (presheaf P k) := by
  letI := b.charted
  exact {
    glues := glues P k
    act := fun U f ↦ LinearMap.pi fun i : Fin (k+1) ↦
      ((weightA P b i.val (k-i.val)).act U f).comp (LinearMap.proj i)
    congr := fun U f g h v ↦ funext fun i ↦
      (weightA P b i.val (k-i.val)).congr U f g h ((v : Pieces P U k) i)
    add := fun U f g v ↦ funext fun i ↦
      (weightA P b i.val (k-i.val)).add U f g ((v : Pieces P U k) i)
    mul := fun U f g v ↦ funext fun i ↦
      (weightA P b i.val (k-i.val)).mul U f g ((v : Pieces P U k) i)
    const := fun U z v ↦ funext fun i ↦
      (weightA P b i.val (k-i.val)).const U z ((v : Pieces P U k) i)
    natural := fun _ _ _ ↦ rfl }

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
