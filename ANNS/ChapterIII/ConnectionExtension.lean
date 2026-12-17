module

public import ANNS.ChapterIII.HolBundleConnection

/-! # ANNS III.2.19. Restriction, the operator on sections, and curvature on arbitrary forms. -/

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

namespace Connection

variable {P} (B : P.Connection)

def D (U : Opens X) : Module.End ℂ (P.MixedForm U) where
  toFun v := ⟨fun a ↦ (B.localOp a.val).extend (v.val a), by
    intro a b ha hb h
    change (B.localOp a).extend (v.val ⟨a,ha⟩) =
      a.transform b h ((B.localOp b).extend (v.val ⟨b,hb⟩))
    rw [mixed_change P v a b ha hb h,B.change a b h]⟩
  map_add' v w := Subtype.ext (funext fun a ↦ (B.localOp a.val).extend.map_add (v.val a) (w.val a))
  map_smul' c v := Subtype.ext
    (funext fun a ↦ (B.localOp a.val).extend.map_smul c (v.val a))

theorem D_apply (v : P.MixedForm U) (a : P.Inside U) :
    (B.D U v).val a = exterior a.val.domain r (v.val a) +
      (B.localOp a.val).matrix *ᵥ v.val a := rfl

theorem restrict_D (h : T ≤ U) (v : P.MixedForm U) :
    P.restrictMixed h (B.D U v) = B.D T (P.restrictMixed h v) := rfl

/-- The differential operator on sections (bidegree (0,0)). -/
def connection (U : Opens X) : P.Form U 0 0 →ₗ[ℂ] P.One U :=
  ((B.D U).comp (P.asMixed U 0 0)).codRestrict _ fun v a i ↦
    one_apply (B.localOp a.val).one_matrix (u := v.val a) (v.property.2 a.val a.property) i

theorem on_sections (v : P.Form U 0 0) (a : P.Inside U)
    (s : Sections a.val.domain r) (e : v.val a = sectionColumn a.val.domain r s) :
    (B.connection U v).val.val a = (B.localOp a.val).D s := by
  change (B.localOp a.val).extend (v.val a) = _
  rw [e,Operator.extend_section]

/-- Equation (146), in any of the local frames over any open set. -/
theorem formula_146 (v : P.MixedForm U) (a : P.Inside U) :
    (B.D U (B.D U v)).val a = curvature (B.localOp a.val).matrix *ᵥ v.val a :=
  (B.localOp a.val).square (v.val a)

end Connection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
