module

public import ANNS.ChapterIII.FiberProductPullback
public import ANNS.ChapterIII.FiberLineSection
public import ANNS.ChapterIII.FiberScalarCech

/-! # ANNS III.2.206–209. The open covering in the total space cut out by the fiber condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2470000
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
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}

def patch (A : Opens ℂ) (i : P.I) : Opens (Total V) where
  carrier := {z | z ∈ domain P A ∧ z.proj ∈ P.U i}
  is_open' := (domain P A).isOpen.inter
    ((P.U i).isOpen.preimage (continuous_iff_continuousAt.mpr (fun z => (P.projection z).1)))

theorem patch_mem : z ∈ patch P A i ↔ z ∈ domain P A ∧ z.proj ∈ P.U i := Iff.rfl

theorem patch_cover (A : Opens ℂ) : iSup (patch P A) = domain P A := by
  apply le_antisymm
  · exact iSup_le fun _ _ h => h.1
  intro z hz
  obtain ⟨i,hi⟩ := P.cover z.proj
  exact Opens.mem_iSup.mpr ⟨i,hz,hi⟩

def subpatch (d : D ≤ A) : OrderedCech.Refinement (X := TopCat.of (Total V)) (patch P A) (patch P D) :=
  ⟨id,fun _ _ hz => ⟨domain_mono P d hz.1,hz.2⟩⟩

variable [T2Space X] [SecondCountableTopology X]
include h r

theorem insert_patch (p : Represents P a) (hi : x ∈ P.U i) (hw : w ∈ A) :
    insert P u i x w ∈ patch P A i := ⟨(p.insert_mem u h r hi).mpr hw,hi⟩

theorem insert_double (p : Represents P a) (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hw : w ∈ A) :
    insert P u i x w ∈ patch P A i ⊓ patch P A j :=
  ⟨insert_patch P u h r p hi hw,(p.insert_mem u h r hi).mpr hw,hj⟩

theorem coord_patch (p : Represents P a) (hz : z ∈ patch P A i) : coord P u i z ∈ A :=
  (p.mem u h r hz.2).mp hz.1

omit r in
theorem coord_switch (p : Represents P a) (hi : z.proj ∈ P.U i) (hj : z.proj ∈ P.U j) :
    coord P u j z = (transition (adjust a u) i j z.proj)⁻¹ * coord P u i z := by
  rw [p.overlap u h hi hj,inv_mul_cancel_left₀ (transition_ne _ _ _ _)]

theorem evaluate_patch (p : Represents P a) {f : X → ℂ → ℂ} {W : Opens X}
    (hf : ProductHol B W A f) (hz : z ∈ patch P A i) (hw : z.proj ∈ W) :
    P.total.Good (fun y => f y.proj (coord P u i y)) z :=
  hf.pullback (P.projection z) (coord_good P u hz.2) hw (coord_patch P u h r p hz)

end ANNS.ChapterIII.FiberExpansion.Line

