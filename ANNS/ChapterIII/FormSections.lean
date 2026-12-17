module

public import ANNS.ChapterIII.FormEntries

/-! # ANNS III.2.17. Smooth bundle-valued forms as compatible coordinate columns on all smaller opens. -/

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

abbrev Inside (U : Opens X) := {a : P.Display // a.base ≤ U}

abbrev Columns (U : Opens X) :=
  ∀ a : P.Inside U, Column a.val.domain r

/-- Equality of the smaller column with the change of frame and coordinates
applied to the larger column. Arbitrary overlaps are tested by restriction. -/
def Matching (v : P.Columns U) : Prop :=
  ∀ (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U) (h : a.base ≤ b.base),
    v ⟨a,ha⟩ = a.transform b h (v ⟨b,hb⟩)

def ofDegree (p q : ℕ) (v : P.Columns U) : Prop :=
  ∀ (a : P.Display) (ha : a.base ≤ U) (i : Fin r),
    v ⟨a,ha⟩ i ∈ Bidegree.forms (Scalar a.domain) a.dim p q

def smoothForms (U : Opens X) (p q : ℕ) : Submodule ℂ (P.Columns U) where
  carrier := {v | P.Matching v ∧ P.ofDegree p q v}
  zero_mem' :=
    ⟨fun _ _ _ _ _ ↦ (map_zero _).symm,fun _ _ _ ↦ Submodule.zero_mem _⟩
  add_mem' {v w} hv hw := by
    constructor
    · intro a b ha hb h
      change v ⟨a,ha⟩ + w ⟨a,ha⟩ = a.transform b h (v ⟨b,hb⟩ + w ⟨b,hb⟩)
      rw [map_add,hv.1 a b ha hb h,hw.1 a b ha hb h]
    exact fun a ha i ↦ Submodule.add_mem _ (hv.2 a ha i) (hw.2 a ha i)
  smul_mem' s v hv := by
    constructor
    · intro a b ha hb h
      change s • v ⟨a,ha⟩ = a.transform b h (s • v ⟨b,hb⟩)
      rw [map_smul,hv.1 a b ha hb h]
    exact fun a ha i ↦ Submodule.smul_mem _ s (hv.2 a ha i)

abbrev Form (U : Opens X) (p q : ℕ) := ↥(P.smoothForms U p q)

namespace Form

variable {P} (v w : P.Form U p q)

theorem change (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U) (h : a.base ≤ b.base) :
    v.val ⟨a,ha⟩ = a.transform b h (v.val ⟨b,hb⟩) := v.property.1 a b ha hb h

theorem degree (a : P.Display) (ha : a.base ≤ U) (i : Fin r) :
    v.val ⟨a,ha⟩ i ∈ Bidegree.forms (Scalar a.domain) a.dim p q := v.property.2 a ha i

theorem ext {v w : P.Form U p q}
    (h : ∀ a ha i, v.val ⟨a,ha⟩ i = w.val ⟨a,ha⟩ i) : v = w :=
  Subtype.ext (funext fun a ↦ funext (h a.val a.property))

end Form

def restrictForm (p q : ℕ) (h : T ≤ U) : P.Form U p q →ₗ[ℂ] P.Form T p q where
  toFun v := ⟨fun a ↦ v.val ⟨a.val,a.property.trans h⟩,
    fun a b ha hb k ↦ v.property.1 a b (ha.trans h) (hb.trans h) k,
    fun a ha i ↦ v.property.2 a (ha.trans h) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
