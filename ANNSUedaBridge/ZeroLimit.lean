module

public import ANNSUedaBridge.ZeroClass
public import ANNSUedaBridge.RadialSystem

/-! # ANNS IV.1.44. Continuous degree-zero coefficient on the limit. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 540000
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

theorem zero_mem (i : ℕ) : (0:ℂ) ∈ stageDisc i :=
  mem_disc.mpr ⟨by rw [norm_zero];exact positive i,by simp⟩

omit [Countable P.I] in
include v in
theorem poly_base : PolynormableSpace ℂ (BaseOne B) :=
  IsInducing.polynormableSpace (f:=v.basis.toLinearEquiv.toLinearMap)
    v.basis.toHomeomorph.isInducing

include h r v in
theorem pull_continuous [Nonempty X] :
    let _ := oneTopology P A
    Continuous (pullBase P l A) := by
  let _ := cycleTopology P A
  let _ := oneTopology P A
  refine (((project_continuous P A).comp (constantCycles_continuous P h r l v)).comp
    v.basis.continuous).congr ?_
  intro y
  exact (constant_project P l v A (v.basis y)).symm.trans
    (congrArg (pullBase P l A) (v.basis.symm_apply_apply y))

def extract (i : ℕ) : (system P).E i →ₗ[ℂ] BaseOne B :=
  term P u h (radial i) p l (zero_mem i)

theorem extract_move (i j : ℕ) (w : i ≤ j) (x : (system P).E i) :
    extract P u h p l j ((system P).move i j w x) = extract P u h p l i x :=
  baseCoeff_natural P u h (radial i) p l (Overlap.untwisted_zero _)
    (radial j) (nested w) x

def zeroTerm : Germ P →ₗ[ℂ] BaseOne B :=
  (system P).descend (extract P u h p l) (extract_move P u h p l)

theorem zeroTerm_germ (i : ℕ) (x : HOne P (stageDisc i)) :
    zeroTerm P u h p l (germ P i x) = constantTerm P u h (radial i) p l x :=
  (system P).descend_apply (extract P u h p l) (extract_move P u h p l) i x

include v in
theorem zeroTerm_continuous : Continuous (zeroTerm P u h p l) := by
  let _ := poly_base P l v
  exact (system P).continuous_descend (extract P u h p l)
    (fun i => term_continuous P u h (radial i) p l (zero_mem i) v)
    (extract_move P u h p l)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
