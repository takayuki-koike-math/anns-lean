module

public import ANNS.ChapterI.HilbertSubquotients

/-! # Degreewise exactness and actual homogeneous subquotients

This identifies the component kernels and cokernels with the corresponding
components of the global kernel and quotient. It supplies the dimension bridge
needed to apply Hilbert--Serre induction to actual modules.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

open DirectSum

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable (ℳ : ℕ → Submodule K M) [Decomposition ℳ]
variable (d : ℕ) (T : M →ₗ[K] M)
variable (hT : ∀ n, ∀ x ∈ ℳ n, T x ∈ ℳ (n + d))

/-- A homogeneous operator restricted to one component. -/
def homogeneousComponentMap (n : ℕ) : ℳ n →ₗ[K] ℳ (n + d) where
  toFun x := ⟨T x, hT n x x.property⟩
  map_add' x y := Subtype.ext (map_add T x.val y.val)
  map_smul' r x := Subtype.ext (map_smul T r x.val)

/-- The component of a global kernel is the kernel of the component map. -/
def kernelComponentEquiv (n : ℕ) :
    submoduleDegree ℳ T.ker n ≃ₗ[K] LinearMap.ker (homogeneousComponentMap ℳ d T hT n) where
  toFun x := ⟨⟨x.val.val, x.property⟩, Subtype.ext x.val.property⟩
  invFun x := ⟨⟨x.val.val, congrArg Subtype.val x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The quotient map on one homogeneous component. -/
def quotientComponentMap (n : ℕ) : ℳ n →ₗ[K] quotientDegree ℳ T.range n where
  toFun x := ⟨T.range.mkQ x, Submodule.mem_map_of_mem (f := T.range.mkQ) x.property⟩
  map_add' x y := Subtype.ext (map_add T.range.mkQ x.val y.val)
  map_smul' r x := Subtype.ext (map_smul T.range.mkQ r x.val)

omit [Decomposition ℳ] in
theorem quotientComponentMap_surjective (n : ℕ) :
    Function.Surjective (quotientComponentMap ℳ T n) := by
  rintro ⟨y, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

include hT in
/-- Exactness in degree `n+d`, including possible zero divisors. -/
theorem quotientComponentMap_kernel (n : ℕ) :
    LinearMap.ker (quotientComponentMap ℳ T (n + d)) =
      LinearMap.range (homogeneousComponentMap ℳ d T hT n) := by
  ext x
  constructor
  · intro hx
    have hx' : x.val ∈ T.range := (Submodule.Quotient.mk_eq_zero T.range).mp
      (congrArg Subtype.val hx)
    obtain ⟨y, hy⟩ := hx'
    refine ⟨decompose ℳ y n, Subtype.ext ?_⟩
    change T (decompose ℳ y n) = x.val
    rw [← homogeneous_map_projection ℳ d T hT, hy, decompose_of_mem_same ℳ x.property]
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero T.range).mpr ⟨y.val, rfl⟩

include hT in
/-- No image can occur below the degree shift. -/
theorem quotientComponentMap_injective_below (n : ℕ) (hn : n < d) :
    Function.Injective (quotientComponentMap ℳ T n) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hx' : x.val ∈ T.range := (Submodule.Quotient.mk_eq_zero T.range).mp
    (congrArg Subtype.val hx)
  obtain ⟨y, hy⟩ := hx'
  apply Subtype.ext
  have hp := homogeneous_map_projection_below ℳ d T hT y n hn
  rwa [hy, decompose_of_mem_same ℳ x.property] at hp

/-- The component of the quotient is the cokernel of the component map. -/
def cokernelComponentEquiv (n : ℕ) :
    (ℳ (n + d) ⧸ LinearMap.range (homogeneousComponentMap ℳ d T hT n)) ≃ₗ[K]
      quotientDegree ℳ T.range (n + d) :=
  (Submodule.quotEquivOfEq (R := K) (M := ℳ (n + d)) _ _
    (quotientComponentMap_kernel ℳ d T hT n).symm).trans
    (LinearMap.quotKerEquivOfSurjective (R := K) (M := ℳ (n + d))
      (M₂ := quotientDegree ℳ T.range (n + d)) (quotientComponentMap ℳ T (n + d))
      (quotientComponentMap_surjective ℳ T (n + d)))

variable [∀ n, Module.Finite K (ℳ n)]

omit [Decomposition ℳ] [∀ n, Module.Finite K (ℳ n)] in
/-- The global-kernel grading has precisely the component-kernel dimensions. -/
theorem kernel_dimensionSeries :
    dimensionSeries (fun n => Module.finrank K (submoduleDegree ℳ T.ker n)) =
      dimensionSeries (kernelDimensions (fun n => ℳ n) d
        (homogeneousComponentMap ℳ d T hT)) := by
  congr 1
  funext n
  exact (kernelComponentEquiv ℳ d T hT n).finrank_eq

omit [∀ n, Module.Finite K (ℳ n)] in
/-- The global-quotient grading has precisely the component-cokernel dimensions. -/
theorem cokernel_dimensionSeries :
    dimensionSeries (fun n => Module.finrank K (quotientDegree ℳ T.range n)) =
      dimensionSeries (cokernelDimensions (fun n => ℳ n) d
        (homogeneousComponentMap ℳ d T hT)) := by
  congr 1
  funext n
  by_cases hn : d ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + d := ⟨n - d, (Nat.sub_add_cancel hn).symm⟩
    rw [cokernelDimensions, ite_eq_left (Nat.le_add_left d j)]
    exact (cokernelComponentEquiv ℳ d T hT j).finrank_eq.symm.trans
      (congrArg (fun i => Module.finrank K
        (ℳ (i + d) ⧸ LinearMap.range (homogeneousComponentMap ℳ d T hT i)))
          (Nat.add_sub_cancel_right j d).symm)
  · rw [cokernelDimensions, ite_eq_right hn]
    exact (LinearEquiv.ofBijective (quotientComponentMap ℳ T n)
      ⟨quotientComponentMap_injective_below ℳ d T hT n (by omega),
        quotientComponentMap_surjective ℳ T n⟩).finrank_eq.symm

include hT in
/-- The Hilbert-series identity with the actual global kernel and quotient. -/
theorem subquotient_series_recurrence :
    (1 - PowerSeries.X ^ d) * dimensionSeries (fun n => Module.finrank K (ℳ n)) =
      dimensionSeries (fun n => Module.finrank K (quotientDegree ℳ T.range n)) -
      PowerSeries.X ^ d *
        dimensionSeries (fun n => Module.finrank K (submoduleDegree ℳ T.ker n)) := by
  rw [cokernel_dimensionSeries ℳ d T hT, kernel_dimensionSeries ℳ d T hT]
  exact series_recurrence (fun n => ℳ n) d (homogeneousComponentMap ℳ d T hT)

end ANNS.Hilbert
