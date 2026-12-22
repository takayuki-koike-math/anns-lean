module

public import ANNS.ChapterIII.DolbeaultGrothendieckCharts
public import ANNS.ChapterIII.ColumnChart
public import ANNS.ChapterIII.BundleDolbeault

/-! # ANNS III.2.114. Restricting a bundle form to any smaller domain of a chart -/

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


open LocalDolbeault Bidegree.WithFrame.Connection
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace Display

variable (a : P.Display)

theorem cut_domain_le (T : Opens X) : (a.cut T).domain ≤ a.domain :=
  fun _ hz ↦ ⟨hz.1,hz.2.1⟩

theorem cut_domain_exists {D : Opens (H a.dim)} (h : D ≤ a.domain)
    (hx : x ∈ a.base) (hd : a.e x ∈ D) :
    ∃ T : Opens X,x ∈ (a.cut T).base ∧ (a.cut T).domain = D := by
  let T : Opens X := ⟨a.e.source ∩ a.e ⁻¹' (D : Set _),a.e.isOpen_inter_preimage D.isOpen⟩
  refine ⟨T,⟨hx,a.source hx,hd⟩,?_⟩
  ext z
  constructor
  · intro hz
    have he : a.e (a.e.symm z) ∈ D := hz.2.2.2
    rwa [a.e.right_inv hz.1] at he
  intro hz
  have hy := h hz
  exact ⟨hy.1,hy.2,a.e.map_target hy.1,show a.e (a.e.symm z) ∈ D by
    rwa [a.e.right_inv hy.1]⟩

theorem transform_cut (T : Opens X) (v : Column a.domain r) (i : Fin r) :
    (a.cut T).transform a (a.cut_le T) v i =
      restrictSmooth (a.cut_domain_le T) (v i) := by
  apply Bidegree.evaluate_ext
  intro z hz
  rw [evaluate_restrict _ _ hz]
  have he := a.at_cut T ((a.cut T).from_domain hz) v i
  unfold atPoint at he
  change evaluate _ (a.e (a.e.symm z)) _ = evaluate _ (a.e (a.e.symm z)) _ at he
  rwa [a.e.right_inv hz.1] at he

def assemble (v : Column a.domain r) (hv : TypedColumn p q v) : P.Form a.base p q :=
  ⟨(a.fromColumn v).val,(a.fromColumn v).property,
    fun b hb ↦ b.transform_degree a hb hv⟩

theorem assemble_column (v : Column a.domain r) (hv : TypedColumn p q v) :
    (a.assemble v hv).val ⟨a,le_rfl⟩ = v := a.fromColumn_apply v

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
