module

public import Oka.AnnihilatorBaseFlat
public import Mathlib.RingTheory.TensorProduct.Finite

/-! A local homomorphism detects nonvanishing of finite modules after scalar extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnnihilatorBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf


open scoped TensorProduct
open IsLocalRing

theorem nonzero (R S M : Type) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] : Nontrivial (S ⊗[R] M) := by
  obtain ⟨I,f,hI,hf⟩ := Module.exists_surjective_quotient_of_finite R M
  let J := I • (⊤ : Submodule R S)
  have k : J ≤ (maximalIdeal S).restrictScalars R := by
    apply Submodule.smul_le.mpr
    intro a ha x _
    rw [Algebra.smul_def]
    have e : I ≤ Ideal.comap (algebraMap R S) (maximalIdeal S) :=
      fun _ hb => show ¬ IsUnit (algebraMap R S _) from
        fun hu => le_maximalIdeal hI hb (isUnit_of_map_unit (algebraMap R S) _ hu)
    exact (maximalIdeal S).mul_mem_right x (e ha)
  have ne : J ≠ ⊤ := by
    intro e
    have m : (1 : S) ∈ J := e ▸ Submodule.mem_top
    exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr (k m))
  have : Nontrivial (S ⧸ J) := (Submodule.Quotient.nontrivial_iff).mpr ne
  have a : Nontrivial ((R ⧸ I) ⊗[R] S) :=
    (TensorProduct.quotTensorEquivQuotSMul S I).surjective.nontrivial
  have b : Nontrivial (M ⊗[R] S) :=
    (LinearMap.rTensor_surjective S hf).nontrivial
  exact (TensorProduct.comm R S M).surjective.nontrivial

theorem detects_zero (R S M : Type) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Subsingleton (S ⊗[R] M) ↔ Subsingleton M := by
  refine ⟨fun h => ?_,fun h => inferInstance⟩
  by_contra! a
  exact (not_nontrivial_iff_subsingleton.mpr h) (nonzero R S M)
end Oka.Grauert.AnnihilatorBase
