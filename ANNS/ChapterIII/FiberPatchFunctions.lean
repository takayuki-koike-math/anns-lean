module

public import ANNS.ChapterIII.FiberPatchProduct

/-! # ANNS III.2. Holomorphic functions on the product patch coming from the base and the fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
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

abbrev baseOpen (i : P.I) := B.object.restrict (P.U i)

abbrev patchOpen (A : Opens ℂ) (i : P.I) := P.total.object.restrict (patch P A i)

theorem patch_global {f : Total V → ℂ} (hf : ∀ y ∈ patch P A i, P.total.Good f y) :
    ∃ b : Ringed.Sections (patchOpen P A i).space ⊤, ∀ y : patch P A i,
      (patchOpen P A i).value (U := ⊤) ⟨y,trivial⟩ b = f y.val := by
  obtain ⟨b,e⟩ := globalize (R := P.total.object) (W := patch P A i)
    (P.total.ofGood _ f hf)
  exact ⟨b,fun y => (e y).trans (Atlas.value _ y)⟩

theorem base_global (A : Opens ℂ) (i : P.I) (s : Ringed.Sections (baseOpen P i).space ⊤) :
    ∃ b : Ringed.Sections (patchOpen P A i).space ⊤, ∀ y : patch P A i,
      (patchOpen P A i).value (U := ⊤) ⟨y,trivial⟩ b =
        (baseOpen P i).value (U := ⊤) ⟨basePoint P A i y,trivial⟩ s := by
  obtain ⟨g,hg⟩ := Kazama.OpenModel.asGlobal (R := B.object) (P := P.U i) s
  let f := Atlas.extend (A := B) (W := P.U i) g
  obtain ⟨b,hb⟩ := patch_global P (A := A) (i := i) (f := fun y => f y.proj)
    (fun y hy => (Atlas.extend_good (A := B) (W := P.U i) g hy.2).comp (P.projection y))
  refine ⟨b,fun y => (hb y).trans ?_⟩
  exact (Atlas.extend_eq (A := B) (W := P.U i) g (basePoint P A i y)).trans
    ((Atlas.value (A := B) _ _).symm.trans (hg (basePoint P A i y)))

variable [T2Space X] [SecondCountableTopology X]
include h r p

theorem fiber_global (i : P.I) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (A : Set ℂ)) :
    ∃ b : Ringed.Sections (patchOpen P A i).space ⊤, ∀ y : patch P A i,
      (patchOpen P A i).value (U := ⊤) ⟨y,trivial⟩ b = g (fiberPoint P u A i y) := by
  exact patch_global P (f := fun y => g (coord P u i y)) (fun y hy =>
    evaluate_patch P u h r p (ProductHol.of_fiber B (P.U i) hg) hy hy.2)

end ANNS.ChapterIII.FiberExpansion.Line
