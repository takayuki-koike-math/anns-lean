module

public import ANNS.ChapterII.SingularOneDifference

/-! # ANNS II.3.81, II.3.85. The image on a locally path connected base consists exactly of the classes with locally vanishing periods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


def LocallyZero (z : SingularCohomology X G 1) : Prop :=
  ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Vanishing V z

theorem global_local (x : Global (GX X G) 1) :
    LocallyZero (SingularEdge.comparison X G 1 x) := by
  obtain ⟨D,a,rfl⟩ := global_rep _ _ x
  rw [SingularEdge.comparison_leg]
  intro y
  obtain ⟨i,hi⟩ := covers D.total y
  exact ⟨D.family i,hi,vanishing_chart D.total a i⟩

variable [LocallyPathConnectedSpace X]

theorem cover_image (hu : iSup U = ⊤) (z : SingularCohomology X G 1) :
    (∃ a, SingularEdge.toSingular hu G 1 a = z) ↔ ∀ i, Vanishing (U i) z := by
  constructor
  · rintro ⟨a,rfl⟩
    exact vanishing_chart hu a
  · obtain ⟨c,rfl⟩ := representative z
    intro h
    choose v hv using fun i ↦ path_primitive_on c (U i) (h i)
    exact ⟨_,difference_class c v hv hu⟩

theorem global_image (z : SingularCohomology X G 1) :
    (∃ x, SingularEdge.comparison X G 1 x = z) ↔ LocallyZero z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact global_local x
  · intro h
    choose V hv hz using h
    have hu : iSup V = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hv x⟩
    obtain ⟨a,ha⟩ := (cover_image hu z).mpr hz
    exact ⟨leg (GX X G).obj 1 hu a,(SingularEdge.comparison_leg hu a).trans ha⟩

def smallClasses (X : TopCat.{u}) (G : Type u) [AddCommGroup G] :
    AddSubgroup (SingularCohomology X G 1) :=
  (SingularEdge.comparison X G 1).range

theorem mem_smallClasses (z : SingularCohomology X G 1) :
    z ∈ smallClasses X G ↔ LocallyZero z := global_image z

def globalEquiv (X : TopCat.{u}) [LocallyPathConnectedSpace X] (G : Type u) [AddCommGroup G] :
    Global (GX X G) 1 ≃+ smallClasses X G :=
  AddEquiv.ofBijective (SingularEdge.comparison X G 1).rangeRestrict
    ⟨fun _ _ he ↦ global_injective G (congrArg Subtype.val he),
      by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩⟩

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
