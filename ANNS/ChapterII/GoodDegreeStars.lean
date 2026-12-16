module

public import ANNS.ChapterII.GoodDegreeIndependence

/-! # ANNS II.3.85. The two degree-one equivalences and the open stars of I.7.20 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval DegreeOne

open ANNS.SimplicialStars CategoryTheory.Abelian
attribute [local instance] has_ext

def globalOne (X : TopCat.{u}) (G : Type u) [AddCommGroup G] :
    Global (GX X G) 1 ≃+ Hs (GX X G) 1 := by
  have := global_degree_one_iso (GX X G)
  exact AddEquiv.ofBijective (globalMap (GX X G) 1).hom
    ⟨(AddCommGrpCat.mono_iff_injective _).mp inferInstance,
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance⟩

def globalOneSingular (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] :
    Global (GX X G) 1 ≃+ SingularCohomology X G 1 :=
  (globalOne X G).trans (proposition_3_81_one hu h G)

theorem globalOneSingular_leg (hu : iSup U = ⊤) (h : Good U) (z : Hc (GX X G) U 1) :
    globalOneSingular hu h G (leg (GX X G).obj 1 hu z) = proposition_3_81_good hu h G 1 z :=
  (congrArg (proposition_3_81_one hu h G) (global_apply (GX X G) 1 hu z)).trans
    (proposition_3_81_one_kappa hu h z)

theorem globalOneSingular_independent {κ : Type u} {V : κ → Opens X}
    (hu : iSup U = ⊤) (h : Good U) (hv : iSup V = ⊤) (g : Good V)
    (G : Type u) [AddCommGroup G] :
    globalOneSingular hu h G = globalOneSingular hv g G := by
  unfold globalOneSingular
  rw [proposition_3_81_one_independent hu h hv g]

variable (T : Triangulation X ι)

def proposition_3_81_stars_one (G : Type u) [AddCommGroup G] :
    Hs (GX X G) 1 ≃+ SingularCohomology X G 1 :=
  proposition_3_81_one (stars_cover T) (stars_good T) G

theorem proposition_3_81_stars_one_agreement (x : SingularCohomology X G 1) :
    (proposition_3_81_stars_one T G).symm x =
      kappa (GX X G) 1 (stars_cover T)
        (toCech (stars T) G 1 (T.ordinaryAbelianCechEquiv G 1 x)) :=
  congrArg (kappa (GX X G) 1 (stars_cover T)) (proposition_3_81_stars_agreement T x)

end ANNS.ChapterII.OrderedCech.TopologicalComparison
