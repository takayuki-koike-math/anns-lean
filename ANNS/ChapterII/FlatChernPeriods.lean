module

public import ANNS.ChapterII.TransitionCoefficients
public import ANNS.ChapterI.SingularCohomologyScalars

/-! # ANNS II.3.86–88. The complex coefficient kernel in any degree via integral periods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology Integral.SimplicialCochains ChainCohomology

variable (X : Type) [TopologicalSpace X] (q : ℕ)

/-- No finiteness is required for this criterion. -/
theorem coefficient_zero_iff (x : SingularCohomology X ℤ q) :
    ordinaryCoefficientMap (simplices X) (fromInteger ℂ 1) q x = 0 ↔
      evalSingular X ℤ q x = 0 := by
  let K := integralSingularComplex X
  let e := singularCohomologyComplexEquiv X ℂ q
  have hn (z : IntegralSingularHomology X q) :
      e (ordinaryCoefficientMap (simplices X) (fromInteger ℂ 1) q x) z =
        (evalSingular X ℤ q x z : ℂ) := by
    have h := congrArg (fun u ↦ u (homologyQuotientEquiv K q z))
      (DualHomology.iota_natural (K.sc q).f.hom (K.sc q).g.hom (boundary_comp K q)
        (fromInteger ℂ 1) x)
    refine h.trans ?_
    change evalSingular X ℤ q x z • (1 : ℂ) = _
    rw [zsmul_eq_mul,mul_one]
  constructor
  · intro h
    ext z
    have he := hn z
    rw [h,map_zero,LinearMap.zero_apply] at he
    exact Int.cast_eq_zero.mp he.symm
  · intro h
    apply e.injective
    rw [map_zero]
    ext z
    rw [hn,h,LinearMap.zero_apply,Int.cast_zero,LinearMap.zero_apply]

theorem torsion_killed (x : SingularCohomology X ℤ q)
    (h : x ∈ Submodule.torsion ℤ (SingularCohomology X ℤ q)) :
    ordinaryCoefficientMap (simplices X) (fromInteger ℂ 1) q x = 0 := by
  obtain ⟨n,hn⟩ := h
  change (n : ℤ) • x = 0 at hn
  rw [coefficient_zero_iff]
  apply LinearMap.ext
  intro z
  have he : (n : ℤ) • evalSingular X ℤ q x z = 0 := by
    rw [← LinearMap.smul_apply,← map_zsmul,hn,map_zero,LinearMap.zero_apply]
  exact (smul_eq_zero.mp he).resolve_left (nonZeroDivisors.ne_zero n.property)

/-- Only the preceding homology group must be finitely generated. -/
theorem coefficient_zero_iff_torsion
    (hf : ∀ i, i + 1 = q → Module.Finite ℤ (IntegralSingularHomology X i))
    (x : SingularCohomology X ℤ q) :
    ordinaryCoefficientMap (simplices X) (fromInteger ℂ 1) q x = 0 ↔
      x ∈ Submodule.torsion ℤ (SingularCohomology X ℤ q) :=
  ⟨fun h ↦ eval_kernel_torsion X q hf (LinearMap.mem_ker.mpr ((coefficient_zero_iff X q x).mp h)),
    torsion_killed X q x⟩

end ANNS.ChapterII.ContinuousAtlas
