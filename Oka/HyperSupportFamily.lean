module

public import Oka.HyperSupportTriangle

/-! Families of supports for locally bounded cohomology. The associated full subcategory is triangulated. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open scoped Topology
universe w
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable {K L : DerivedCategory.Plus (SheafOfModules.{0} R)}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}

structure SupportFamily (X : Type) [TopologicalSpace X] where
  accepts : Set X → Prop
  empty : accepts ∅
  subset : ∀ {E F : Set X}, accepts E → IsClosed F → F ⊆ E → accepts F
  union : ∀ {E F : Set X}, accepts E → accepts F → accepts (E ∪ F)

namespace SupportFamily
variable (B : SupportFamily X)

variable (R) in
def onLocal : ObjectProperty (DerivedCategory.Plus (SheafOfModules.{0} R)) :=
  fun M => locallyBounded R M ∧ B.accepts (totalSupport M)

instance closed_iso : (B.onLocal R).IsClosedUnderIsomorphisms where
  of_iso := by
    intro M N e h
    exact ⟨(locallyBounded R).prop_of_iso e h.1,(total_iso e) ▸ h.2⟩

instance closed_shift : (B.onLocal R).IsStableUnderShift ℤ where
  isStableUnderShiftBy r := by
    constructor
    intro M h
    exact ⟨(locallyBounded R).le_shift r M h.1,by rw [total_shift]; exact h.2⟩

theorem closed_middle (T : Triangle (DerivedCategory.Plus (SheafOfModules.{0} R)))
    (e : T ∈ distTriang _) (a : B.onLocal R T.obj₁) (b : B.onLocal R T.obj₃) :
    B.onLocal R T.obj₂ :=
  let t := local_middle T e a.1 b.1
  ⟨t,B.subset (B.union a.2 b.2) (total_closed _ t) (total_middle T e)⟩

open ZeroObject in
instance tri : (B.onLocal R).IsTriangulated where
  toContainsZero := ⟨⟨0,isZero_zero _,local_of_upper _ 0,by rw [total_zero (isZero_zero _)]; exact B.empty⟩⟩
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (B.closed_middle)
end SupportFamily
end Oka.Grauert.Hyper
