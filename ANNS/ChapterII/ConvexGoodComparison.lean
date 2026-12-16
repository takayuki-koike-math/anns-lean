module

public import ANNS.ChapterII.ConvexGoodTriangulation
public import ANNS.ChapterII.GoodOpenAcyclic
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS II.3.81. Čech, sheaf and ordinary cohomology on a triangulated space

The triangulation of I.7.20 suffices. Its stars form a good cover and every
open subspace has cofinal good covers, proving the Leray condition in all
degrees. Both isomorphisms respect changes of the coefficient group.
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

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open ANNS.SimplicialStars ANNS.Integral.SimplicialCochains ANNS.SmallSingular
open CategoryTheory.Abelian
attribute [local instance] has_ext

variable (T : Triangulation X ι)

include T in
theorem leray_of_triangulation {J : Type u} {V : J → Opens X}
    (G : Type u) [AddCommGroup G] (hv : iSup V = ⊤) (h : Good V) :
    Leray (GX X G) V := by
  let : MetrizableSpace X := ANNS.LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact leray_of_goodRefinements G hv h (fun _ _ _ ↦
    ⟨inferInstance,inferInstance,goodRefinements_of_triangulation_open T _⟩)

theorem stars_leray (G : Type u) [AddCommGroup G] : Leray (GX X G) (stars T) :=
  leray_of_triangulation T G (stars_cover T) (stars_good T)

def proposition_3_81_sheaf (G : Type u) [AddCommGroup G] (n : ℕ) :
    Hs (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  sheafToSingular (stars_good T) (stars_leray T G) n

def proposition_3_81_cech (G : Type u) [AddCommGroup G] (n : ℕ) :
    Global (GX X G) n ≃+ Hs (GX X G) n := by
  let : MetrizableSpace X := ANNS.LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact proposition_3_81_global X G n

def proposition_3_81 (G : Type u) [AddCommGroup G] (n : ℕ) :
    Global (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  (proposition_3_81_cech T G n).trans (proposition_3_81_sheaf T G n)

theorem proposition_3_81_cech_natural (f : F →ₗ[ℤ] G) (x : Global (GX X F) n) :
    proposition_3_81_cech T G n (globalCoeff (coefficient X f) n x) =
      Sheaf.H.map (coefficient X f) n (proposition_3_81_cech T F n x) :=
  global_natural (coefficient X f) n x

theorem proposition_3_81_sheaf_natural (f : F →ₗ[ℤ] G) (x : Hs (GX X F) n) :
    proposition_3_81_sheaf T G n (Sheaf.H.map (coefficient X f) n x) =
      ordinaryCoefficientMap (singular X) f n (proposition_3_81_sheaf T F n x) :=
  sheafToSingular_natural (stars_good T) (stars_leray T F) (stars_leray T G) f x

theorem proposition_3_81_natural (f : F →ₗ[ℤ] G) (x : Global (GX X F) n) :
    proposition_3_81 T G n (globalCoeff (coefficient X f) n x) =
      ordinaryCoefficientMap (singular X) f n (proposition_3_81 T F n x) := by
  unfold proposition_3_81
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,proposition_3_81_cech_natural,
    proposition_3_81_sheaf_natural]

theorem proposition_3_81_leg (x : Hc (GX X G) (stars T) n) :
    proposition_3_81 T G n (leg (GX X G).obj n (stars_cover T) x) =
      proposition_3_81_stars T G n x := by
  change proposition_3_81_sheaf T G n (globalMap (GX X G) n _) = _
  rw [global_apply]
  exact sheafToSingular_kappa (stars_good T) (stars_leray T G) x

theorem proposition_3_81_agreement (x : ANNS.AlgebraicTopology.SingularCohomology X G n) :
    (proposition_3_81 T G n).symm x =
      leg (GX X G).obj n (stars_cover T)
        (toCech (stars T) G n (T.ordinaryAbelianCechEquiv G n x)) := by
  apply (proposition_3_81 T G n).injective
  rw [AddEquiv.apply_symm_apply,proposition_3_81_leg,← proposition_3_81_stars_agreement,
    LinearEquiv.apply_symm_apply]

def proposition_3_81_of_triangulable (h : Triangulable X) (G : Type u) [AddCommGroup G]
    (n : ℕ) : Global (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  proposition_3_81 h.choose_spec.some G n

end ANNS.ChapterII.OrderedCech.TopologicalComparison
