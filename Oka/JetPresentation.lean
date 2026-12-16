module

public import Oka.ResidueSpace

/-! Generators descend to a surjection on each ideal quotient, with an explicit linear map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetLength
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R V : Type} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]
variable [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
variable {I : Type} [Fintype I] (J : Ideal R) (v : I → V)


abbrev scalars := R ⧸ J.restrictScalars ℂ

abbrev pieces (V : Type) [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] :=
  V ⧸ (J • (⊤ : Submodule R V)).restrictScalars ℂ

abbrev reduce (x : R) : scalars J := Submodule.Quotient.mk x

abbrev out (V : Type) [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] :
    V →ₗ[ℂ] pieces J V :=
  ((J • (⊤ : Submodule R V)).restrictScalars ℂ).mkQ

def coordinate (x : V) : scalars J →ₗ[ℂ] pieces J V :=
  (J.restrictScalars ℂ).mapQ ((J • (⊤ : Submodule R V)).restrictScalars ℂ)
    ((LinearMap.toSpanSingleton R V x).restrictScalars ℂ)
    (fun _ ha => Submodule.smul_mem_smul (I := J) ha Submodule.mem_top)

def sumMap : (I → scalars J) →ₗ[ℂ] pieces J V :=
  ∑ i, (coordinate J (v i)).comp (LinearMap.proj i)

theorem sumMap_reduce (a : I → R) :
    sumMap J v (reduce J ∘ a) = out J V (Fintype.linearCombination R v a) := by
  rw [sumMap,LinearMap.sum_apply,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem onto (h : Function.Surjective (Fintype.linearCombination R v)) :
    Function.Surjective (sumMap J v) := by
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨a,rfl⟩ := h x
  exact ⟨_,sumMap_reduce J v a⟩

theorem finite (h : Function.Surjective (Fintype.linearCombination R v))
    (hj : FiniteDimensional ℂ (scalars J)) : FiniteDimensional ℂ (pieces J V) :=
  Module.Finite.of_surjective _ (onto J v h)

theorem source_dimension (I : Type) [Fintype I] (hj : FiniteDimensional ℂ (scalars J)) :
    Module.finrank ℂ (I → scalars J) = Fintype.card I * Module.finrank ℂ (scalars J) := by
  rw [Module.finrank_pi_fintype]
  simp

theorem bound (h : Function.Surjective (Fintype.linearCombination R v))
    (hj : FiniteDimensional ℂ (scalars J)) :
    Module.finrank ℂ (pieces J V) ≤ Fintype.card I * Module.finrank ℂ (scalars J) :=
  (LinearMap.finrank_le_finrank_of_surjective (onto J v h)).trans_eq (source_dimension J I hj)

end Oka.Grauert.JetLength
