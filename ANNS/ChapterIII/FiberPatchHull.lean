module

public import ANNS.ChapterIII.FiberPatchFunctions

/-! # ANNS III.2.205–209. Bounds for both projections of the holomorphic hull of a compact subset. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
open Kazama.Suspension ANNS.ChapterIII.Coherence
variable (h : P.IsUnitaryFlat) (r : Radial A) (p : Represents P a)

variable {K : Set (patch P A i)}

theorem base_hull (y : patch P A i) (hy : y ∈ HolomorphicHull (patchOpen P A i) K) :
    basePoint P A i y ∈ HolomorphicHull (baseOpen P i) (basePoint P A i '' K) := by
  intro s r b
  obtain ⟨f,hf⟩ := base_global P A i s
  rw [← hf y]
  exact hy f r fun z hz => (congrArg norm (hf z)).le.trans (b _ ⟨z,hz,rfl⟩)

variable [T2Space X] [SecondCountableTopology X]
include h r p

theorem fiber_hull (k : IsCompact K) :
    let H := HolomorphicHull (patchOpen P A i) K
    IsCompact (closure (fiberPoint P u A i '' H)) ∧ closure (fiberPoint P u A i '' H) ⊆ A := by
  let H := HolomorphicHull (patchOpen P A i) K
  have v (g : ℂ → ℂ) (l : AnalyticOnNhd ℂ g (A : Set ℂ)) (R : ℝ)
      (b : ∀ y ∈ K, ‖g (fiberPoint P u A i y)‖ ≤ R) :
      ∀ y ∈ H, ‖g (fiberPoint P u A i y)‖ ≤ R := by
    obtain ⟨f,hf⟩ := fiber_global P u h r p i l
    intro y hy
    rw [← hf y]
    exact hy f R fun z hz => (congrArg norm (hf z)).le.trans (b z hz)
  exact bounded_coordinate (S := H) (D := A) (fiberPoint P u A i)
    (fiberPoint_continuous P u A i) (fun y => coord_patch P u h r p y.property) k
    (v id (fun _ _ => analyticAt_id)) (fun z hz => v (fun y => (y - z)⁻¹)
      (fun y hy => (analyticAt_id.sub analyticAt_const).inv
        (sub_ne_zero.mpr fun e => hz ((show y = z from e) ▸ hy))))

include u in
theorem patch_separates (s : SeparatesPoints (baseOpen P i)) :
    SeparatesPoints (patchOpen P A i) := by
  intro x y ne
  by_cases b : basePoint P A i x = basePoint P A i y
  · obtain ⟨f,hf⟩ := fiber_global P u h r p i (g := id) (fun _ _ => analyticAt_id)
    exact ⟨f,fun e => ne ((patchEquiv P u h r p i).injective
      (Prod.ext b (Subtype.ext ((hf x).symm.trans (e.trans (hf y))))))⟩
  obtain ⟨f,hf⟩ := s _ _ b
  obtain ⟨g,hg⟩ := base_global P A i f
  exact ⟨g,fun e => hf ((hg x).symm.trans (e.trans (hg y)))⟩

end ANNS.ChapterIII.FiberExpansion.Line

