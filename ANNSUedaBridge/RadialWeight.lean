module

public import ANNSUedaBridge.HomogeneousEdges

/-! # ANNS IV.3.4. Scaling the fiber reads off one monomial -/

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

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

include hd in
theorem edge_weight (i n : ℕ) (c : Overlap.Cocycle B (adjust a u) (stageDisc i) F)
    (j k : Fin (panels P i).size) (hj : z ∈ (panels P i).patch j)
    (hk : z ∈ (panels P i).patch k) :
    d.weight n (edge P u h p e i c j k) z =
    edge P u h p e i (hol P u c (radial i) n) j k z := by
  let r := numbering P j
  let s := numbering P k
  have hr : z.proj ∈ P.U r := hj.2
  have hs : z.proj ∈ P.U s := hk.2
  rw [edge_at _ _ _ _ _ _ _ j k hj hk]
  refine radial_piece (radial i) (zero_mem i) n (c.hol.fiber hr hs) (coord P u r z) ?_
  have h₀ : ∀ᶠ t in 𝓝 (0:ℂ),d.act t z ∈ domain P (stageDisc i) :=
    (d.time z).continuousAt.eventually
      ((domain P (stageDisc i)).isOpen.mem_nhds (center_le P i (d.center z)))
  filter_upwards [h₀] with t ht
  rw [hd] at ht ⊢
  exact (edge_at P u h p e i c j k (z:=LinearModel.scale t z)
    ⟨ht,hr⟩ ⟨ht,hs⟩).trans (congrArg (F r s z.proj) (coord_scale P u r z t))

end Monomial
end LinearTube
end
end ANNS.ChapterIV.JetTopology
