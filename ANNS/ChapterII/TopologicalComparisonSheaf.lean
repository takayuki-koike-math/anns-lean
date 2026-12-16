module

public import ANNS.ChapterII.TopologicalComparison
public import ANNS.ChapterII.CechLerayComparison

/-! # ANNS II.3.81. The canonical comparison with derived sheaf cohomology

The map to derived cohomology exists without a Leray assumption. It is
bijective in degree zero, injective in degree one, and bijective in every
degree under the local acyclicity hypothesis of II.3.79(ii).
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

open ANNS.Integral.SimplicialCochains ANNS.SmallSingular
open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext

def singularToSheaf (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] (n : ℕ) :
    ANNS.AlgebraicTopology.SingularCohomology X G n →+ Hs (GX X G) n :=
  (kappa (GX X G) n hu).comp (singularToCech hu h G n).toLinearMap.toAddMonoidHom

theorem singularToSheaf_natural (hu : iSup U = ⊤) (h : Good U) (f : F →ₗ[ℤ] G)
    (x : ANNS.AlgebraicTopology.SingularCohomology X F n) :
    singularToSheaf hu h G n (ordinaryCoefficientMap (singular X) f n x) =
      Sheaf.H.map (coefficient X f) n (singularToSheaf hu h F n x) := by
  exact (congrArg (kappa (GX X G) n hu) (singularToCech_coefficient hu h f x)).trans
    (kappa_natural (coefficient X f) hu (singularToCech hu h F n x))

def proposition_3_81_zero (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] :
    Hs (GX X G) 0 ≃+ ANNS.AlgebraicTopology.SingularCohomology X G 0 :=
  (AddEquiv.ofBijective (singularToSheaf hu h G 0)
    ((bijective_zero _ hu).comp (singularToCech hu h G 0).bijective)).symm

theorem proposition_3_81_one_injective (hu : iSup U = ⊤) (h : Good U) (G : Type u)
    [AddCommGroup G] : Function.Injective (singularToSheaf hu h G 1) :=
  (degree_one_inj _ hu).comp (singularToCech hu h G 1).injective

def sheafToSingular (h : Good U) (hl : Leray (GX X G) U) (n : ℕ) :
    Hs (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  (AddEquiv.ofBijective (singularToSheaf hl.1 h G n)
    ((leray_bijective hl n).comp (singularToCech hl.1 h G n).bijective)).symm

theorem sheafToSingular_kappa (h : Good U) (hl : Leray (GX X G) U)
    (x : Hc (GX X G) U n) :
    sheafToSingular h hl n (kappa (GX X G) n hl.1 x) = proposition_3_81_good hl.1 h G n x := by
  apply (sheafToSingular h hl n).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact congrArg (kappa (GX X G) n hl.1) ((singularToCech hl.1 h G n).apply_symm_apply x).symm

theorem sheafToSingular_natural (h : Good U) (hF : Leray (GX X F) U)
    (hG : Leray (GX X G) U) (f : F →ₗ[ℤ] G) (x : Hs (GX X F) n) :
    sheafToSingular h hG n (Sheaf.H.map (coefficient X f) n x) =
      ordinaryCoefficientMap (singular X) f n (sheafToSingular h hF n x) := by
  obtain ⟨a,rfl⟩ := (leray_bijective hF n).2 x
  rw [← kappa_natural,sheafToSingular_kappa,sheafToSingular_kappa]
  exact proposition_3_81_good_natural hF.1 h f a

end ANNS.ChapterII.OrderedCech.TopologicalComparison
