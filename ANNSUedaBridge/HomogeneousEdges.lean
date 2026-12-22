module

public import ANNSUedaBridge.WeightLaurent
public import ANNSUedaBridge.MonomialDetection
public import ANNSUedaBridge.LinearTruncation

/-! # ANNS IV.3.4. Reading a Laurent cocycle in the surface charts -/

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

namespace Monomial
open Overlap

open scoped Manifold ContDiff
variable [Finite P.I]
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm
open scoped Panels Functions
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)]
  (e : SurfaceMatch P.total)

def edge (i : ℕ) (c : Overlap.Cocycle B (adjust a u) (stageDisc i) F)
    (j k : Fin (panels P i).size) : Total V → ℂ :=
  Functions.lift ((compare P e i (toCycle P u h (radial i) p c)).val j k).val

theorem edge_at (i : ℕ) (c : Overlap.Cocycle B (adjust a u) (stageDisc i) F)
    (j k : Fin (panels P i).size) (hj : z ∈ (panels P i).patch j)
    (hk : z ∈ (panels P i).patch k) :
    edge P u h p e i c j k z =
      F (numbering P j) (numbering P k) z.proj (coord P u (numbering P j) z) := by
  let v := toCycle P u h (radial i) p c
  have hj' : z ∈ lattice P i (numbering P j) := hj
  have hk' : z ∈ lattice P i (numbering P k) := hk
  refine (Functions.value ((compare P e i v).val j k) (x:=z) ⟨hj,hk⟩).trans ?_
  refine (compare_at P e i v j k hj hk).trans ?_
  rw [Scalar.entry_eq _ _ _ hj' hk']
  exact read_write_one P u h (radial i) p c.hol _ _ ⟨z,hj,hk⟩

theorem as_class [CompactSpace X] (hr : ReducedAnalyticCurve (center V))
    (i : ℕ) (c : Overlap.Cocycle B (adjust a u) (stageDisc i) F) :
    let _ := Families.natural (center V)
    germIso P h l e hr (germ P i (firstClass P u h (radial i) p c)) =
    ((panels P i).analytic (compare P e i (toCycle P u h (radial i) p c))).cohomology :=
  germIso_apply P h l e hr i (toCycle P u h (radial i) p c)

end Monomial
end LinearTube
end
end ANNS.ChapterIV.JetTopology
