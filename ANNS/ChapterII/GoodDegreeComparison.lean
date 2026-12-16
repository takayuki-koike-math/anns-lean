module

public import ANNS.ChapterII.GoodDegreeDescent

/-! # ANNS II.3.81. Degree one with no Leray or separation hypothesis -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.CousinData
open scoped Classical
open Topology Filter unitInterval

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext

/-- For locally constant abelian coefficients it suffices that every nonempty
chart be nullhomotopic in X. There is no condition on its intersections. -/
theorem kappa_one_bijective (hu : iSup U = ⊤) (h : DegreeOne.Trivializing U)
    (G : Type u) [AddCommGroup G] : Function.Bijective (kappa (GX X G) 1 hu) := by
  refine ⟨degree_one_inj _ hu,?_⟩
  intro y
  have h₁ := global_degree_one_surj_step (seq (GX X G))
  obtain ⟨z,rfl⟩ := h₁ y
  obtain ⟨D,w,rfl⟩ := global_rep (GX X G) 1 z
  obtain ⟨a,ha,rfl⟩ := cl_surj w
  obtain ⟨b⟩ := DegreeOne.coordinates a h D.total ha
  exact ⟨_,(b.same_class D.total hu ha).trans (global_apply _ _ _ _).symm⟩

theorem proposition_3_81_one_surjective (hu : iSup U = ⊤) (h : Good U)
    (G : Type u) [AddCommGroup G] : Function.Surjective (singularToSheaf hu h G 1) :=
  (kappa_one_bijective hu (DegreeOne.trivializing_of_good h) G).2.comp
    (singularToCech hu h G 1).surjective

theorem proposition_3_81_one_bijective (hu : iSup U = ⊤) (h : Good U)
    (G : Type u) [AddCommGroup G] : Function.Bijective (singularToSheaf hu h G 1) :=
  ⟨proposition_3_81_one_injective hu h G,proposition_3_81_one_surjective hu h G⟩

def proposition_3_81_one (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] :
    Hs (GX X G) 1 ≃+ ANNS.AlgebraicTopology.SingularCohomology X G 1 :=
  (AddEquiv.ofBijective _ (proposition_3_81_one_bijective hu h G)).symm

theorem proposition_3_81_one_kappa (hu : iSup U = ⊤) (h : Good U) (x : Hc (GX X G) U 1) :
    proposition_3_81_one hu h G (kappa (GX X G) 1 hu x) = proposition_3_81_good hu h G 1 x := by
  apply (proposition_3_81_one hu h G).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact congrArg (kappa (GX X G) 1 hu) ((singularToCech hu h G 1).apply_symm_apply x).symm

theorem proposition_3_81_one_natural (hu : iSup U = ⊤) (h : Good U)
    (f : F →ₗ[ℤ] G) (x : Hs (GX X F) 1) :
    proposition_3_81_one hu h G (Sheaf.H.map (coefficient X f) 1 x) =
      ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap (ANNS.SmallSingular.singular X) f 1
        (proposition_3_81_one hu h F x) := by
  obtain ⟨a,rfl⟩ := (kappa_one_bijective hu (DegreeOne.trivializing_of_good h) F).2 x
  rw [← kappa_natural,proposition_3_81_one_kappa,proposition_3_81_one_kappa]
  exact proposition_3_81_good_natural hu h f a

end ANNS.ChapterII.OrderedCech.TopologicalComparison
