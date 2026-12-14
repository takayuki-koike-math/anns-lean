module

public import ANNS.ChapterI.FrechetCohomologyDuality
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The degree-zero endpoint of the signed Frechet dual complex

No artificial incoming map is needed: the original zero cohomology is
the actual kernel, and the dual group is the actual cokernel of the
signed transpose. Restriction is proved bijective using Hahn--Banach and
the open mapping theorem, with next-cohomology Hausdorffness as input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.TopologicalCohomology

variable {B C : Type*}
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    (g : B →L[ℂ] C) (s : ℂ)

def zeroDualBoundary : StrongDual ℂ C →L[ℂ] StrongDual ℂ B := s • ContinuousLinearMap.precomp ℂ g

abbrev ZeroDualCohomology := StrongDual ℂ B ⧸ (zeroDualBoundary g s).range

def zeroDualPairing : ZeroDualCohomology g s →ₗ[ℂ] StrongDual ℂ g.ker :=
  (zeroDualBoundary g s).range.liftQ
    (ContinuousLinearMap.precomp ℂ g.ker.subtypeL).toLinearMap (by
      rintro _ ⟨T,rfl⟩
      apply ContinuousLinearMap.ext
      intro η
      change s*T (g η.val)=0
      rw [show g η.val=0 from η.property,map_zero,mul_zero])

omit [IsTopologicalAddGroup B] in
theorem zeroDualPairing_mk (T : StrongDual ℂ B) (η : g.ker) :
    zeroDualPairing g s (Submodule.Quotient.mk T) η=T η.val := rfl

omit [IsTopologicalAddGroup B] in
theorem zeroDualPairing_surjective [PolynormableSpace ℂ B] : Surjective (zeroDualPairing g s) := by
  intro T
  obtain ⟨S,hS⟩ := StrongDual.exists_extension g.ker T
  refine ⟨Submodule.Quotient.mk S,?_⟩
  apply ContinuousLinearMap.ext
  intro η
  exact hS η

theorem zeroDualPairing_injective [PolynormableSpace ℂ C]
    (hs : s ≠ 0) (ho : IsOpenMap g.rangeRestrict) : Injective (zeroDualPairing g s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨T,rfl⟩ := (zeroDualBoundary g s).range.mkQ_surjective z
  have ha : T ∈ DualPair.weakAnnihilator g.ker := by
    intro η hη
    exact congrArg (fun L : StrongDual ℂ g.ker ↦ L ⟨η,hη⟩) hz
  rw [← ANNS.Frechet.transpose_range_eq_annihilator_of_open g ho] at ha
  obtain ⟨S,hS⟩ := ha
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨s⁻¹ • S,?_⟩
  apply ContinuousLinearMap.ext
  intro η
  change s*(s⁻¹*S (g η))=T η
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  exact congrArg (fun L : StrongDual ℂ B ↦ L η) hS

def zeroDualityEquivOfOpen [PolynormableSpace ℂ B] [PolynormableSpace ℂ C]
    (hs : s ≠ 0) (ho : IsOpenMap g.rangeRestrict) :
    ZeroDualCohomology g s ≃ₗ[ℂ] StrongDual ℂ g.ker :=
  LinearEquiv.ofBijective (zeroDualPairing g s)
    ⟨zeroDualPairing_injective g s hs ho,zeroDualPairing_surjective g s⟩

end ANNS.TopologicalCohomology

namespace ANNS.TopologicalCohomology

variable {B C D : Type*}
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [PolynormableSpace ℂ B] [CompleteSpace B] [FirstCountableTopology B]
    [Module ℝ B] [IsScalarTower ℝ ℂ B] [ContinuousSMul ℝ B]
    [AddCommGroup C] [Module ℂ C] [UniformSpace C] [IsUniformAddGroup C]
    [PolynormableSpace ℂ C] [ContinuousSMul ℂ C] [T2Space C]
    [CompleteSpace C] [FirstCountableTopology C] [Module ℝ C] [IsScalarTower ℝ ℂ C]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [T2Space D]
    (g : B →L[ℂ] C) (h : C →L[ℂ] D) (hgh : h.comp g=0) (s : ℂ) (hs : s ≠ 0)

def zeroDualityEquiv [T2Space (Cohomology g h hgh)] :
    ZeroDualCohomology g s ≃ₗ[ℂ] StrongDual ℂ g.ker := by
  have hc := range_closed_of_hausdorff g h hgh
  let : CompleteSpace g.range := hc.completeSpace_coe
  let : FirstCountableTopology g.range :=
    Topology.IsInducing.firstCountableTopology (f := g.range.subtype) .subtypeVal
  exact zeroDualityEquivOfOpen g s hs (rangeRestrict_open_frechet g)

theorem zeroDualityEquiv_apply [T2Space (Cohomology g h hgh)] (z : ZeroDualCohomology g s) :
    zeroDualityEquiv g h hgh s hs z=zeroDualPairing g s z := rfl

def finiteNextZeroDualityEquiv [FiniteDimensional ℂ (Cohomology g h hgh)] :
    ZeroDualCohomology g s ≃ₗ[ℂ] StrongDual ℂ g.ker := by
  let : T2Space (Cohomology g h hgh) := finite_cohomology_t2 g h hgh
  exact zeroDualityEquiv g h hgh s hs

def finiteZeroAlgebraicDualEquiv [T2Space B] [ContinuousSMul ℂ B]
    [FiniteDimensional ℂ g.ker] [FiniteDimensional ℂ (Cohomology g h hgh)] :
    ZeroDualCohomology g s ≃ₗ[ℂ] Module.Dual ℂ g.ker :=
  (finiteNextZeroDualityEquiv g h hgh s hs).trans LinearMap.toContinuousLinearMap.symm

include h hgh hs in
theorem zeroDual_finrank [T2Space B] [ContinuousSMul ℂ B]
    [FiniteDimensional ℂ g.ker] [FiniteDimensional ℂ (Cohomology g h hgh)] :
    Module.finrank ℂ (ZeroDualCohomology g s)=Module.finrank ℂ g.ker := by
  rw [(finiteZeroAlgebraicDualEquiv g h hgh s hs).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.TopologicalCohomology
