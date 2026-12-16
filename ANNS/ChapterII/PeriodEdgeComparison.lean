module

public import ANNS.ChapterII.PeriodEdgeGlobal

/-! # ANNS II.3.81–84. Agreement in all degrees with ordinary singular integration. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

open Bundle NativeIdentityFlat NativeIdentityCanonical
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open NativeCechFlat LocalDeRham.ScalarDescent
variable (hu : iSup U = ⊤) (hU : Good U)

theorem equal_total (m : ℕ) (a : forms U E m) (z : cycles U ℂ m)
    (he : Primitive.scalarComparison E U hU m (formClass U E m a) = cl _ (closed z)) :
    let K := NativeCechFlat.signedDiagram (cocycle M 1) (flat M 1) (atlas M 1 E) U
    K.total.classOf K.d_square m (globalTotalCycle (cocycle M 1) (flat M 1) (atlas M 1 E) U m a) =
      K.total.classOf K.d_square m (parallelTotalCycle (cocycle M 1) (flat M 1) (atlas M 1 E)
        U m (parallelCycle E U hU m z)) := by
  let c := cocycle M 1
  let hc := flat M 1
  let A := atlas M 1 E
  let h := Primitive.nativeGood U hU
  let y := formClass U E m a
  have e : (Primitive.parallelTotal c hc A U h m).symm
      (globalGeneralTotalEquiv c hc A U m y) =
      parallelClassOf c hc A U m (parallelCycle E U hU m z) := by
    rw [← constants_class, ← he, Primitive.scalarComparison, AddEquiv.trans_apply,
      AddEquiv.apply_symm_apply]
    rfl
  exact (globalGeneralTotal_classOf c hc A U m a).symm.trans
    ((Primitive.parallelTotal c hc A U h m).symm_apply_eq.mp e)

theorem equal_periods (m : ℕ) (a : forms U E m) (b : ordinary (M := M) m)
    (z : cycles U ℂ m)
    (ha : Primitive.scalarComparison E U hU m (formClass U E m a) = cl _ (closed z))
    (hb : singularToCech hu hU ℂ m (singularClass m b) = cl _ (closed z)) :
    ordinaryPeriodCohomology D m (Primitive.toGlobal E U D hu m (formClass U E m a)) =
      singularClass m b := by
  obtain ⟨v,hv,h⟩ := global_image U E D hu m a
  obtain ⟨w,hw,hw'⟩ := smooth_total U hu hU (subcomplex E M).ι m b z hb
  symm
  apply ordinaryPeriod_unique
  rw [ordinary_value,← hv]
  symm
  apply detect U E hu (toSC v) (pull (subcomplex E M).ι m b)
  rw [union_class,hw']
  exact transport _ _ (periodHom U E D) h
    ((constant_image U E D hU m z).trans hw.symm) (equal_total U E hU m a z ha)

theorem singular_period (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    ordinaryPeriodCohomology D m x =
      proposition_3_81_good hu hU ℂ m (Primitive.globalComparison E U hU D hu m x) := by
  obtain ⟨y,rfl⟩ := (Primitive.toGlobal E U D hu m).surjective x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨w,hw⟩ := (nerveEquiv hU.connected ℂ m).surjective
    (Primitive.scalarComparison E U hU m (formClass U E m a))
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change cl _ (closed z) = _ at hw
  obtain ⟨b,hb⟩ := exists_ordinary m (proposition_3_81_good hu hU ℂ m (cl _ (closed z)))
  have hh : Primitive.globalComparison E U hU D hu m
      (Primitive.toGlobal E U D hu m (formClass U E m a)) = cl _ (closed z) := by
    change Primitive.scalarComparison E U hU m ((Primitive.toGlobal E U D hu m).symm
      (Primitive.toGlobal E U D hu m (formClass U E m a))) = _
    rw [LinearEquiv.symm_apply_apply,hw]
  have eq := equal_periods U E D hu hU m a b z hw.symm
    (by rw [hb,proposition_3_81_good,LinearEquiv.apply_symm_apply])
  exact (eq.trans hb).trans (congrArg (proposition_3_81_good hu hU ℂ m) hh.symm)

end ANNS.ChapterII.CechPeriod
