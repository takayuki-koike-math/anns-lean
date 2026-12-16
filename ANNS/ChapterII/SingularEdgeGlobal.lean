module

public import ANNS.ChapterII.SingularEdgePull
public import ANNS.ChapterII.TopologicalComparisonGlobal

/-! # ANNS II.3.81. The map from the actual Čech colimit, before any triangulation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}

variable {f : Y ⟶ X} {g : Z ⟶ Y}

theorem ordinaryPull_id (z : AlgebraicTopology.SingularCohomology X G m) :
    ordinaryPull (𝟙 X) G m z = z := by
  obtain ⟨a,rfl⟩ := ordinary_rep z
  rw [ordinaryPull_class]
  rfl

theorem ordinaryPull_comp (f : Y ⟶ X) (g : Z ⟶ Y)
    (z : AlgebraicTopology.SingularCohomology X G m) :
    ordinaryPull (g ≫ f) G m z = ordinaryPull g G m (ordinaryPull f G m z) := by
  obtain ⟨a,rfl⟩ := ordinary_rep z
  rw [ordinaryPull_class,ordinaryPull_class,ordinaryPull_class]
  rfl

theorem over_refine {V : κ → Opens X} (r : Refinement U V) (hu : iSup U = ⊤)
    (z : Hc (GX X G) U m) :
    (refinement r).onCover hu G m z = onH (GX X G).obj r m z := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  rw [Over.onCover_cl,cl_pull]
  rfl

theorem toSingular_refine {V : κ → Opens X} (r : Refinement U V)
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) (z : Hc (GX X G) U m) :
    toSingular hv G m (onH (GX X G).obj r m z) = toSingular hu G m z := by
  rw [← over_refine r hu,Over.onCover_natural,ordinaryPull_id]

theorem comparison_exists (X : TopCat.{u}) (G : Type u) [AddCommGroup G] (m : ℕ) :
    ∃! k : Global (GX X G) m ⟶ AddCommGrpCat.of (AlgebraicTopology.SingularCohomology X G m),
      ∀ {ι : Type u} (U : ι → Opens X) (hu : iSup U = ⊤),
        leg (GX X G).obj m hu ≫ k = AddCommGrpCat.ofHom (toSingular hu G m) := by
  apply universal
  intro ι κ U V hu hv r
  apply ConcreteCategory.hom_ext
  intro z
  rw [ConcreteCategory.comp_apply]
  exact toSingular_refine (G := G) (m := m) r hu hv z

def comparison (X : TopCat.{u}) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Global (GX X G) m →+ AlgebraicTopology.SingularCohomology X G m :=
  (comparison_exists X G m).choose.hom

theorem comparison_leg (hu : iSup U = ⊤) (z : Hc (GX X G) U m) :
    comparison X G m (leg (GX X G).obj m hu z) = toSingular hu G m z :=
  ConcreteCategory.congr_hom ((comparison_exists X G m).choose_spec.1 U hu) z

theorem comparison_good (hu : iSup U = ⊤) (h : Good U) (z : Hc (GX X G) U m) :
    comparison X G m (leg (GX X G).obj m hu z) = proposition_3_81_good hu h G m z :=
  (comparison_leg hu z).trans (toSingular_good hu h z)

theorem section_good (hu : iSup U = ⊤) (h : Good U)
    (z : AlgebraicTopology.SingularCohomology X G m) :
    comparison X G m (leg (GX X G).obj m hu (singularToCech hu h G m z)) = z := by
  rw [comparison_good hu h,proposition_3_81_good,LinearEquiv.symm_apply_apply]

theorem good_leg_injective (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Injective (leg (GX X G).obj m hu) := by
  intro a b e
  apply (proposition_3_81_good hu h G m).injective
  rw [← comparison_good hu h,← comparison_good hu h,e]

theorem good_refine_injective {V : κ → Opens X} (r : Refinement U V)
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Injective (onH (GX X G).obj r m) := by
  intro a b e
  apply (proposition_3_81_good hu h G m).injective
  rw [← toSingular_good hu h,← toSingular_good hu h,← toSingular_refine r hu hv,
    ← toSingular_refine r hu hv b,e]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
