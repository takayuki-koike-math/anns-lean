module

public import ANNS.ChapterI.UCTPureTensor
public import Mathlib.Analysis.Complex.Basic

/-! # Mini-Exercise II.3.88(i), Appendix p.878, on singular cohomology

The torsion calculation of I.7.23 and the natural evaluation map of I.7.22 suffice.
In particular no finite generation hypothesis in degree two is necessary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open Function
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology Integral.SimplicialCochains ChainCohomology

variable (X : Type) [TopologicalSpace X] [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]

theorem eval_two_injective : Injective (evalSingular X ℤ 2) := by
  obtain ⟨e⟩ := mini_exercise_7_23 X
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have h := eval_kernel_torsion X 2 (fun i hi ↦ by
    have : i = 1 := by omega
    subst i
    infer_instance) (LinearMap.mem_ker.mpr hx)
  have ht : Submodule.torsion ℤ (IntegralSingularHomology X 1) = ⊥ :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance
  have he : e ⟨x,h⟩ = 0 := by
    apply Subtype.ext
    have hz := (e ⟨x,h⟩).property
    exact ht.le hz
  exact congrArg Subtype.val (e.injective (he.trans e.map_zero.symm))

/-- The actual coefficient map induced by postcomposition of integral cochains. -/
theorem coefficient_injective {G : Type} [AddCommGroup G]
    (f : ℤ →ₗ[ℤ] G) (hf : Injective f) :
    Injective (ordinaryCoefficientMap (simplices X) f 2) := by
  intro x y h
  apply eval_two_injective X
  apply LinearMap.ext
  intro z
  apply hf
  let K := integralSingularComplex X
  have hn (a : SingularCohomology X ℤ 2) :
      evalSingular X G 2 (ordinaryCoefficientMap (simplices X) f 2 a) z =
        f (evalSingular X ℤ 2 a z) :=
    congrArg (fun u ↦ u (homologyQuotientEquiv K 2 z))
      (DualHomology.iota_natural (K.sc 2).f.hom (K.sc 2).g.hom (boundary_comp K 2) f a)
  rw [← hn, ← hn, h]

theorem mini_exercise_3_88_i_singular :
    Injective (ordinaryCoefficientMap (simplices X) (fromInteger ℂ 1) 2) := by
  apply coefficient_injective X
  intro a b h
  change a • (1 : ℂ) = b • (1 : ℂ) at h
  simpa only [zsmul_eq_mul, mul_one, Int.cast_inj] using h

end ANNS.ChapterII.Transition
