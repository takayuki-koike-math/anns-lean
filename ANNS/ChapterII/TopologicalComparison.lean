module

public import ANNS.ChapterII.TopologicalComparisonQuotient

/-! # ANNS II.3.81. Ordinary singular cohomology and Čech cohomology of G_X

The second assertion, for the actual open stars in I.7.20, is a special
case of the comparison for arbitrary good covers. No sheaf-cohomological
acyclicity assumption on the stars is needed for this assertion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open ANNS.SimplicialStars

theorem covers (hu : iSup U = ⊤) (x : X) : ∃ i, x ∈ sets U i :=
  Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)

/-- The inverse of the displayed good-cover isomorphism. -/
def singularToCech (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] (n : ℕ) :
    ANNS.AlgebraicTopology.SingularCohomology X G n ≃ₗ[ℤ] Hc (GX X G) U n :=
  (ANNS.Integral.SmallSingular.goodOpenCoverOrdinaryCechEquiv X (sets U)
    (fun i ↦ (U i).isOpen) (covers hu) G h n).trans (nerveEquiv h.connected G n)

theorem singularToCech_coefficient (hu : iSup U = ⊤) (h : Good U) (f : F →ₗ[ℤ] G)
    (x : ANNS.AlgebraicTopology.SingularCohomology X F n) :
    singularToCech hu h G n
        (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap (ANNS.SmallSingular.singular X) f n x) =
      hm U (coefficient X f) n (singularToCech hu h F n x) := by
  let E := ANNS.Integral.SmallSingular.goodOpenCoverOrdinaryCechEquiv X (sets U)
    (fun i ↦ (U i).isOpen) (covers hu) F h n
  exact (congrArg (toCech U G n)
    (ANNS.Integral.SmallSingular.goodOpenCoverOrdinaryCechEquiv_coefficient
      X (sets U) f (fun i ↦ (U i).isOpen) (covers hu) h n x)).trans (toCech_coefficient f (E x))

def proposition_3_81_good (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] (n : ℕ) :
    Hc (GX X G) U n ≃ₗ[ℤ] ANNS.AlgebraicTopology.SingularCohomology X G n :=
  (singularToCech hu h G n).symm

theorem proposition_3_81_good_natural (hu : iSup U = ⊤) (h : Good U) (f : F →ₗ[ℤ] G)
    (x : Hc (GX X F) U n) :
    proposition_3_81_good hu h G n (hm U (coefficient X f) n x) =
      ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap (ANNS.SmallSingular.singular X) f n
        (proposition_3_81_good hu h F n x) := by
  apply (singularToCech hu h G n).injective
  unfold proposition_3_81_good
  rw [LinearEquiv.apply_symm_apply,singularToCech_coefficient,LinearEquiv.apply_symm_apply]

variable (T : Triangulation X ι)

def stars : T.Vertex → Opens X := fun i ↦ ⟨T.openStar i,T.isOpen_openStar i⟩

theorem stars_cover : iSup (stars T) = ⊤ :=
  top_unique (fun x _ ↦ Opens.mem_iSup.mpr (T.openStar_cover x))

theorem stars_good : Good (stars T) := T.tuple_intersection_contractible

def proposition_3_81_stars (G : Type u) [AddCommGroup G] (n : ℕ) :
    Hc (GX X G) (stars T) n ≃ₗ[ℤ] ANNS.AlgebraicTopology.SingularCohomology X G n :=
  proposition_3_81_good (stars_cover T) (stars_good T) G n

/-- Agreement with the precise map of I.7.24 for the given triangulation. -/
theorem proposition_3_81_stars_agreement (x : ANNS.AlgebraicTopology.SingularCohomology X G n) :
    (proposition_3_81_stars T G n).symm x =
      toCech (stars T) G n (T.ordinaryAbelianCechEquiv G n x) := rfl

end ANNS.ChapterII.OrderedCech.TopologicalComparison
