module

public import ANNS.ChapterIII.DisplayCocycle

/-! # ANNS III.2.19. A prescribed column gives a form on the entire chart domain. -/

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

namespace Display

variable {P} (a b c : P.Display)

def fromColumn : Column a.domain r →ₗ[ℂ] P.MixedForm a.base where
  toFun v := ⟨fun b ↦ b.val.transform a b.property v,
    fun b c _ hc h ↦ (b.transform_comp c a h hc v).symm⟩
  map_add' v w := Subtype.ext (funext fun b ↦ (b.val.transform a b.property).map_add v w)
  map_smul' t v := Subtype.ext (funext fun b ↦ (b.val.transform a b.property).map_smul t v)

theorem fromColumn_apply (v : Column a.domain r) :
    (a.fromColumn v).val ⟨a,le_rfl⟩ = v := a.transform_self v

theorem column_from (v : P.MixedForm a.base) :
    a.fromColumn (v.val ⟨a,le_rfl⟩) = v :=
  Subtype.ext (funext fun b ↦ (P.mixed_change v b.val a b.property le_rfl b.property).symm)

def columnEquiv : Column a.domain r ≃ₗ[ℂ] P.MixedForm a.base :=
  { a.fromColumn with
    invFun := fun v ↦ v.val ⟨a,le_rfl⟩
    left_inv := a.fromColumn_apply
    right_inv := a.column_from }

def localSection : Sections a.domain r →ₗ[ℂ] P.Form a.base 0 0 where
  toFun s := ⟨(a.fromColumn (sectionColumn _ _ s)).val,
    (a.fromColumn (sectionColumn _ _ s)).property,
    fun b h ↦ b.transform_degree a h (v := sectionColumn _ _ s) (fun i ↦ scalar_degree (s i))⟩
  map_add' s t := Subtype.ext (congrArg (fun v : P.MixedForm a.base ↦ v.val)
    ((a.fromColumn.comp (sectionColumn _ _)).map_add s t))
  map_smul' c s := Subtype.ext (congrArg (fun v : P.MixedForm a.base ↦ v.val)
    ((a.fromColumn.comp (sectionColumn _ _)).map_smul c s))

theorem localSection_apply (s : Sections a.domain r) :
    (a.localSection s).val ⟨a,le_rfl⟩ = sectionColumn _ _ s :=
  a.fromColumn_apply _

theorem form_ext {v w : P.Form a.base p q}
    (he : v.val ⟨a,le_rfl⟩ = w.val ⟨a,le_rfl⟩) : v = w := by
  apply Form.ext
  intro b hb i
  rw [Form.change v b a hb le_rfl hb,Form.change w b a hb le_rfl hb,he]

theorem restrict_localSection (h : a.base ≤ b.base) (u : Sections b.domain r) :
    P.restrictForm 0 0 h (b.localSection u) =
      a.localSection (sectionChange (a.substitution b h) (a.transitionMatrix b h) u) := by
  apply a.form_ext
  rw [a.localSection_apply,sectionChange_eq]
  exact a.transition_eq b h (sectionColumn _ _ u)

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
