module

public import ANNS.ChapterIII.ScalarStandardDisplay

/-! # ANNS III.2.118. Conjugation of distribution forms on the manifold -/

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

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Distribution

abbrev Sections (A : Atlas X) := (line A).CurrentForm

variable (a b : (line A).Display)

/-- The actual scalar coefficient, in the canonical trivialization. -/
def coeff (ha : a.base ≤ U) : Sections A U p q →ₗ[ℂ] Field (Current a.domain) a.dim where
  toFun v := v.val ⟨standard a,ha⟩ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem typed (ha : a.base ≤ U) (v : Sections A U p q) :
    coeff a ha v ∈ forms (Current a.domain) a.dim p q :=
  CurrentForm.degree v (standard a) ha 0

theorem coeff_ext {v w : Sections A U p q}
    (e : ∀ a ha, coeff a ha v = coeff a ha w) : v = w := by
  apply CurrentForm.ext
  intro a ha i
  have he : v.val ⟨standard a,ha⟩ = w.val ⟨standard a,ha⟩ := by
    funext j
    rw [Subsingleton.elim j 0]
    exact e a ha
  rw [CurrentForm.change v a (standard a) ha ha le_rfl,
    CurrentForm.change w a (standard a) ha ha le_rfl,he]

def barColumn (v : Sections A U p q) (ha : a.base ≤ U) : DistributionColumn a.domain 1 :=
  fun _ ↦ barField (barCurrent a.domain) (coeff a ha v)

theorem bar_transition (v : Sections A U p q) (ha : a.base ≤ U)
    (hb : b.base ≤ U) (h : a.base ≤ b.base) :
    barColumn a v ha = (standard a).transformCurrent (standard b) h (barColumn b v hb) := by
  funext j
  rw [Subsingleton.elim j 0,standard_current a b]
  have e := congrFun (CurrentForm.change v (standard a) (standard b) ha hb h) 0
  rw [standard_current a b] at e
  unfold barColumn
  change barField (barCurrent a.domain) (v.val ⟨standard a,ha⟩ 0) = _
  rw [e,pull_conj a b h]
  rfl

def reflect (v : Sections A U p q) : Sections A U q p := by
  refine ⟨fun z ↦ z.val.transformCurrent (standard z.val) le_rfl (barColumn z.val v z.property),?_,?_⟩
  · intro a b ha hb h
    change a.transformCurrent (standard a) le_rfl (barColumn a v ha) =
      a.transformCurrent b h (b.transformCurrent (standard b) le_rfl (barColumn b v hb))
    rw [bar_transition a b v ha hb h,Display.transformCurrent_comp,Display.transformCurrent_comp]
  intro a ha i
  exact a.transformCurrent_degree (standard a) le_rfl (S := barColumn a v ha)
    (fun _ ↦ bar_degree (barCurrent a.domain) (typed a ha v)) i

theorem coeff_reflect (ha : a.base ≤ U) (v : Sections A U p q) :
    coeff a ha (reflect v) = barField (barCurrent a.domain) (coeff a ha v) :=
  congrFun ((standard a).transformCurrent_self (barColumn a v ha)) 0

def bar : Sections A U p q →ₗ⋆[ℂ] Sections A U q p where
  toFun := reflect
  map_add' x y := coeff_ext fun a ha ↦ by simp only [map_add,coeff_reflect]
  map_smul' c x := coeff_ext fun a ha ↦ by simp only [coeff_reflect,map_smul,map_smulₛₗ]

theorem coeff_bar (ha : a.base ≤ U) (v : Sections A U p q) :
    coeff a ha (bar v) = barField (barCurrent a.domain) (coeff a ha v) :=
  coeff_reflect a ha v

theorem involution (v : Sections A U p q) : bar (bar v) = v := by
  apply coeff_ext
  intro a ha
  rw [coeff_bar,coeff_bar]
  exact current_twice _

abbrev anti : Sections A U p q →ₗ[ℂ] Sections A U p (q+1) := (line A).currentDbar U p q

theorem coeff_anti (ha : a.base ≤ U) (v : Sections A U p q) :
    coeff a ha (anti v) = onCurrents a.domain .anti (coeff a ha v) := rfl

end Distribution

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
