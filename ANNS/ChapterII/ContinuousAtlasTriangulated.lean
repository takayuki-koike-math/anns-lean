module

public import ANNS.ChapterII.ContinuousAtlasLog
public import ANNS.ChapterII.ContinuousAtlasTensor
public import ANNS.ChapterII.TopologicalComparisonGlobal

/-! # ANNS II.3.81 and II.3.86. Integral comparison in degree two

I.7.37 and the exponential sequence classify the same bundles. Agreement
on the logarithmic representatives proves that the canonical comparison
is bijective for integral coefficients in degree two without any
sheaf acyclicity hypothesis on the open stars.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

open ANNS.SimplicialStars

variable (T : Triangulation X ι)

set_option maxHeartbeats 4000000 in
theorem chern_commutes [T2Space X] [ParacompactSpace X] (L : LineClass.Lines X) :
    singularToSheaf (stars_cover T) (stars_good T) ℤ 2 (LineClass.remark_I_7_37 T L) =
      example_3_86_lines X L := by
  let := LineClass.metric_of_triangulation T
  obtain ⟨n,c,hc,hn⟩ := LineClass.represent (LineClass.stars T) (mini_exercise_7_26 X ℂˣ ℂ L)
  have h := LineClass.remark_I_7_37_apply T L hc.symm hn
  have eq := congrArg (fun z : LineClass.H2 (LineClass.stars T) ↦
    kappa (GX X ℤ) 2 (stars_cover T) (toCech (stars T) ℤ 2 z)) h
  have eh := congrArg (fun q : DataClasses X ℂˣ ↦
    example_3_86 X (dataEquiv X ℂˣ q)) hc
  exact eq.trans ((chern_rep hn).trans eh)

theorem integer_two_bijective :
    Function.Bijective (singularToSheaf (stars_cover T) (stars_good T) ℤ 2) := by
  let := LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let e := (LineClass.remark_I_7_37 T).symm.trans (example_3_86_lines X)
  have h : ⇑(singularToSheaf (stars_cover T) (stars_good T) ℤ 2) = ⇑e := by
    funext x
    obtain ⟨L,rfl⟩ := (LineClass.remark_I_7_37 T).surjective x
    rw [chern_commutes]
    exact (congrArg (example_3_86_lines X) ((LineClass.remark_I_7_37 T).symm_apply_apply L)).symm
  rw [h]
  exact e.bijective

def proposition_3_81_integer_two : Hs (GX X ℤ) 2 ≃+ LineClass.IntegralH2 X :=
  (AddEquiv.ofBijective _ (integer_two_bijective T)).symm

theorem integer_two_kappa (x : Hc (GX X ℤ) (stars T) 2) :
    proposition_3_81_integer_two T (kappa (GX X ℤ) 2 (stars_cover T) x) =
      proposition_3_81_stars T ℤ 2 x := by
  apply (proposition_3_81_integer_two T).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact congrArg (kappa (GX X ℤ) 2 (stars_cover T))
    ((singularToCech (stars_cover T) (stars_good T) ℤ 2).apply_symm_apply x).symm

def proposition_3_81_global_integer_two : Global (GX X ℤ) 2 ≃+ LineClass.IntegralH2 X :=
  let := LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  (proposition_3_81_global X ℤ 2).trans (proposition_3_81_integer_two T)

theorem integer_two_leg (x : Hc (GX X ℤ) (stars T) 2) :
    proposition_3_81_global_integer_two T (leg (GX X ℤ).obj 2 (stars_cover T) x) =
      proposition_3_81_stars T ℤ 2 x :=
  (congrArg (proposition_3_81_integer_two T) (global_apply (GX X ℤ) 2 (stars_cover T) x)).trans
    (integer_two_kappa T x)

theorem example_3_86_triangulated [T2Space X] [ParacompactSpace X] (L : LineClass.Lines X) :
    proposition_3_81_integer_two T (example_3_86_lines X L) = LineClass.remark_I_7_37 T L :=
  by
    apply (proposition_3_81_integer_two T).symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact (chern_commutes T L).symm

/-- In particular the equivalence constructed in I.7.37 takes the tensor
product to addition, with the same sign convention as II.3.86. -/
def remark_I_7_37_additive : LineClass.Lines X ≃+ LineClass.IntegralH2 X :=
  let := LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  (chernAddEquiv X).trans (proposition_3_81_integer_two T)

theorem remark_I_7_37_additive_apply (L : LineClass.Lines X) :
    remark_I_7_37_additive T L = LineClass.remark_I_7_37 T L := by
  let := LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact example_3_86_triangulated T L

theorem remark_I_7_37_tensor (P Q : Presentation X ℂˣ ℂ) :
    LineClass.remark_I_7_37 T (bundleClass (tensorBundle P Q)) =
      LineClass.remark_I_7_37 T (bundleClass P) + LineClass.remark_I_7_37 T (bundleClass Q) := by
  rw [bundleClass_tensor,← remark_I_7_37_additive_apply,← remark_I_7_37_additive_apply,
    ← remark_I_7_37_additive_apply,map_add]

end ANNS.ChapterII.ContinuousAtlas
