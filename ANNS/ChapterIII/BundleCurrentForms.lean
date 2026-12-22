module

public import ANNS.ChapterIII.DistributionCocycle

/-! # ANNS III.2.114. Currents on the given holomorphic bundle and their intrinsic Dolbeault operator -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

variable (P)

abbrev CurrentColumns (U : Opens X) :=
  ∀ a : P.Inside U, DistributionColumn a.val.domain r

/-- Equality of the smaller column with the change of frame and coordinates
applied to the larger column. Arbitrary overlaps are tested by restriction. -/
def CurrentMatching (v : P.CurrentColumns U) : Prop :=
  ∀ (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U) (h : a.base ≤ b.base),
    v ⟨a,ha⟩ = a.transformCurrent b h (v ⟨b,hb⟩)

def currentDegree (p q : ℕ) (v : P.CurrentColumns U) : Prop :=
  ∀ (a : P.Display) (ha : a.base ≤ U) (i : Fin r),
    v ⟨a,ha⟩ i ∈ Bidegree.forms (Current a.domain) a.dim p q

def distributionCurrents (U : Opens X) (p q : ℕ) : Submodule ℂ (P.CurrentColumns U) where
  carrier := {v | P.CurrentMatching v ∧ P.currentDegree p q v}
  zero_mem' :=
    ⟨fun _ _ _ _ _ ↦ (map_zero _).symm,fun _ _ _ ↦ Submodule.zero_mem _⟩
  add_mem' {v w} hv hw := by
    constructor
    · intro a b ha hb h
      change v ⟨a,ha⟩ + w ⟨a,ha⟩ = a.transformCurrent b h (v ⟨b,hb⟩ + w ⟨b,hb⟩)
      rw [map_add,hv.1 a b ha hb h,hw.1 a b ha hb h]
    exact fun a ha i ↦ Submodule.add_mem _ (hv.2 a ha i) (hw.2 a ha i)
  smul_mem' s v hv := by
    constructor
    · intro a b ha hb h
      change s • v ⟨a,ha⟩ = a.transformCurrent b h (s • v ⟨b,hb⟩)
      rw [map_smul,hv.1 a b ha hb h]
    exact fun a ha i ↦ Submodule.smul_mem _ s (hv.2 a ha i)

abbrev CurrentForm (U : Opens X) (p q : ℕ) := ↥(P.distributionCurrents U p q)

namespace CurrentForm

variable {P} (v w : P.CurrentForm U p q)

theorem change (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U) (h : a.base ≤ b.base) :
    v.val ⟨a,ha⟩ = a.transformCurrent b h (v.val ⟨b,hb⟩) := v.property.1 a b ha hb h

theorem degree (a : P.Display) (ha : a.base ≤ U) (i : Fin r) :
    v.val ⟨a,ha⟩ i ∈ Bidegree.forms (Current a.domain) a.dim p q := v.property.2 a ha i

theorem ext {v w : P.CurrentForm U p q}
    (h : ∀ a ha i, v.val ⟨a,ha⟩ i = w.val ⟨a,ha⟩ i) : v = w :=
  Subtype.ext (funext fun a ↦ funext (h a.val a.property))

end CurrentForm

def restrictCurrent (p q : ℕ) (h : T ≤ U) : P.CurrentForm U p q →ₗ[ℂ] P.CurrentForm T p q where
  toFun v := ⟨fun a ↦ v.val ⟨a.val,a.property.trans h⟩,
    fun a b ha hb k ↦ v.property.1 a b (ha.trans h) (hb.trans h) k,
    fun a ha i ↦ v.property.2 a (ha.trans h) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def currentDbar (U : Opens X) (p q : ℕ) : P.CurrentForm U p q →ₗ[ℂ] P.CurrentForm U p (q+1) where
  toFun v := by
    refine ⟨fun a ↦ dbarColumn (v.val a),?_,?_⟩
    · intro a b ha hb h
      change dbarColumn (v.val ⟨a,ha⟩) =
        a.transformCurrent b h (dbarColumn (v.val ⟨b,hb⟩))
      rw [CurrentForm.change v a b ha hb h,a.transformCurrent_anti]
    exact fun a ha i ↦ anti_shift _ (CurrentForm.degree v a ha i)
  map_add' v w := CurrentForm.ext fun a h i ↦
    map_add (onCurrents a.domain .anti) (v.val ⟨a,h⟩ i) (w.val ⟨a,h⟩ i)
  map_smul' z v := CurrentForm.ext fun a h i ↦ map_smul (onCurrents a.domain .anti) z (v.val ⟨a,h⟩ i)

theorem current_coordinate (v : P.CurrentForm U p q) (a : P.Display) (h : a.base ≤ U) (i : Fin r) :
    (P.currentDbar U p q v).val ⟨a,h⟩ i = onCurrents a.domain .anti (v.val ⟨a,h⟩ i) := rfl

theorem currentDbar_change (v : P.CurrentForm U p q) (a b : P.Display) (ha : a.base ≤ U)
    (hb : b.base ≤ U) (h : a.base ≤ b.base) :
    dbarColumn (v.val ⟨a,ha⟩) =
      a.transformCurrent b h (dbarColumn (v.val ⟨b,hb⟩)) :=
  CurrentForm.change (P.currentDbar U p q v) a b ha hb h

theorem currentDbar_restrict (h : T ≤ U) (v : P.CurrentForm U p q) :
    P.restrictCurrent p (q+1) h (P.currentDbar U p q v) =
      P.currentDbar T p q (P.restrictCurrent p q h v) := rfl

theorem currentDbar_square (v : P.CurrentForm U p q) :
    P.currentDbar U p (q+1) (P.currentDbar U p q v) = 0 :=
  CurrentForm.ext fun a ha i ↦ (mini_exercise_1_10 a.domain .anti).2.2 (v.val ⟨a,ha⟩ i)


end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
