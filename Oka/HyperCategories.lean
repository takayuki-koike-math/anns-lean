module

public import Oka.HyperReflect

/-! Bounded-below and bounded derived full subcategories for a stable class of cohomology objects. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {P : C → Prop} (s : Stable P)

def Stable.plus (_s : Stable P) : ObjectProperty (DerivedCategory.Plus C) :=
  onCohomology P

instance Stable.plus_iso : s.plus.IsClosedUnderIsomorphisms := s.isoClosed

instance Stable.plus_tri : s.plus.IsTriangulated := s.triangulated

def Stable.bounded : ObjectProperty (DerivedCategory.Plus C) :=
  s.plus ⊓ DerivedCategory.Plus.TStructure.t.minus

instance Stable.bounded_iso : s.bounded.IsClosedUnderIsomorphisms := by
  unfold Stable.bounded
  infer_instance

instance Stable.bounded_tri : s.bounded.IsTriangulated := by
  unfold Stable.bounded
  infer_instance

abbrev Stable.Above := s.plus.FullSubcategory
abbrev Stable.Both := s.bounded.FullSubcategory

theorem Stable.plus_iff (K : DerivedCategory.Plus C) :
    s.plus K ↔ ∀ i, P (coh K i) := Iff.rfl

theorem Stable.bounded_iff (K : DerivedCategory.Plus C) :
    s.bounded K ↔ (∀ i, P (coh K i)) ∧ ∃ n : ℤ, K.IsLE n := Iff.rfl

def Stable.inclusion : s.Both ⥤ s.Above :=
  s.plus.lift s.bounded.ι (fun K => K.property.1)

instance Stable.inclusion_shift : s.inclusion.CommShift ℤ := by
  unfold Stable.inclusion
  infer_instance

instance Stable.inclusion_tri : s.inclusion.IsTriangulated := by
  unfold Stable.inclusion
  infer_instance
end Oka.Grauert.Hyper
