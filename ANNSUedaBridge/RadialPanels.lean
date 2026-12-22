module

public import ANNSUedaBridge.SurfaceSections
public import ANNSUedaBridge.RadialRows
public import ANNSUedaBridge.CompactZeroSection
public import ANNSUedaBridge.UnionRefinement

/-! # ANNS IV.6.14. The fixed radial panels, their numbering and their shrinking maps. -/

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

open scoped Manifold ContDiff
variable [Finite P.I]

def numbering : Fin (Nat.card P.I) ≃ P.I := (Finite.equivFin P.I).symm

def panels (n : ℕ) : Panels (center V) where
  size := Nat.card P.I
  patch i := lattice P n (numbering P i)
  small i := by
    let _ : SecondCountableTopology (Total V) := (complex P).countable
    infer_instance
  covers z hz := by
    obtain ⟨j,hj⟩ := P.cover z.proj
    obtain ⟨i,rfl⟩ := (numbering P).surjective j
    exact ⟨i,center_le P n hz,hj⟩

def align (n : ℕ) : SurfaceMatch.Alignment (panels P n) (lattice P n) :=
  ⟨numbering P,fun _ => rfl⟩

theorem whole (n : ℕ) : (panels P n).whole = domain P (stageDisc n) := by
  change (⨆ i,lattice P n (numbering P i)) = _
  rw [(numbering P).surjective.iSup_comp (lattice P n)]
  exact patch_cover P _

def refinement {n m : ℕ} (a : n ≤ m) : Panels.Refines (panels P m) (panels P n) :=
  ⟨id,fun i => decreasing P a (numbering P i)⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
