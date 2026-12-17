module

public import ANNS.ChapterIII.ConnectionDescent
public import ANNS.ChapterIII.FormSections

/-! # ANNS III.2.19. Matching columns of inhomogeneous forms and the inclusion of bidegrees. -/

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

def mixed (U : Opens X) : Submodule ℂ (P.Columns U) where
  carrier := {v | P.Matching v}
  zero_mem' := fun _ _ _ _ _ ↦ (map_zero _).symm
  add_mem' {v w} hv hw a b ha hb h := by
    change v ⟨a,ha⟩ + w ⟨a,ha⟩ = a.transform b h (v ⟨b,hb⟩ + w ⟨b,hb⟩)
    rw [map_add,hv a b ha hb h,hw a b ha hb h]
  smul_mem' c v hv a b ha hb h := by
    change c • v ⟨a,ha⟩ = a.transform b h (c • v ⟨b,hb⟩)
    rw [map_smul,hv a b ha hb h]

abbrev MixedForm (U : Opens X) := ↥(P.mixed U)

def asMixed (U : Opens X) (p q : ℕ) : P.Form U p q →ₗ[ℂ] P.MixedForm U :=
  Submodule.inclusion (show P.smoothForms U p q ≤ P.mixed U from fun _ hv ↦ hv.1)

theorem asMixed_injective (U : Opens X) (p q : ℕ) :
    Function.Injective (P.asMixed U p q) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun w : P.MixedForm U ↦ w.val) h)

def restrictMixed (h : T ≤ U) : P.MixedForm U →ₗ[ℂ] P.MixedForm T where
  toFun v := ⟨fun a ↦ v.val ⟨a.val,a.property.trans h⟩,
    fun a b ha hb k ↦ v.property a b (ha.trans h) (hb.trans h) k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oneForms (U : Opens X) : Submodule ℂ (P.MixedForm U) where
  carrier := {v | ∀ a i, OneForm (v.val a i)}
  zero_mem' _ _ := one_iff.mpr (Submodule.zero_mem _)
  add_mem' ha hb a i := (ha a i).add (hb a i)
  smul_mem' c _ hv a i := one_iff.mpr (Submodule.smul_mem _ c (one_iff.mp (hv a i)))

abbrev One (U : Opens X) := ↥(P.oneForms U)

theorem mixed_change (v : P.MixedForm U) (a b : P.Display) (ha : a.base ≤ U)
    (hb : b.base ≤ U) (h : a.base ≤ b.base) :
    v.val ⟨a,ha⟩ = a.transform b h (v.val ⟨b,hb⟩) := v.property a b ha hb h

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
