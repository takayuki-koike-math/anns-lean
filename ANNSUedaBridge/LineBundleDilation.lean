module

public import ANNSUedaBridge.RegularScaling
public import ANNSUedaBridge.BundleSurfaceMatch

/-! # ANNS IV.6.14. The holomorphic deformation of the zero section is scalar multiplication. -/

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

def dilation (P : HolBundle.Presentation B V 1) (b : B.Pure 1) :
    let _ := charted P b
    Dilation (center V) := by
  let _ := charted P b
  exact {
    act := scale
    hol := regular_scale P b
    center := fun z => zero_smul ℂ z.snd
    one := by
      rintro ⟨x,v⟩
      change (⟨x,(1 : ℂ) • v⟩ : Total V) = ⟨x,v⟩
      rw [one_smul]
    fixed := by
      rintro t ⟨x,v⟩ hv
      change v = 0 at hv
      change (⟨x,t • v⟩ : Total V) = ⟨x,v⟩
      rw [hv,smul_zero] }

theorem dilation_apply (t : ℂ) (z : Total V) :
    let _ := charted P b
    (dilation P b).act t z = (⟨z.proj,t • z.snd⟩ : Total V) := rfl

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
