module

public import ANNS.ChapterIII.CoefficientDifferentiation
public import ANNS.ChapterIII.LocalScalarStokes

/-! # ANNS III.2.105. Stokes for every constant coefficient functional in every dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


open MeasureTheory
variable {K : Set (H n)}

theorem derived_integral (u : Local U) (hk : IsCompact K) (he : K ⊆ U)
    (hu : ∀ z ∈ U, z ∉ K → evaluate U z u = 0) (s : Side) (l : Alg n →ₗ[ℂ] ℂ) :
    Integrable (fun z ↦ l (evaluate U z (onForms U s u))) ∧
      (∫ z, l (evaluate U z (onForms U s u))) = 0 := by
  simp_rw [apply_derived]
  have H (i : Fin n) :=
    partial_integral (Bidegree.component (afterLetter l s i) u) hk he
      (fun z hz ht ↦ by rw [component_eval,hu z hz ht,map_zero]) s i
  exact ⟨integrable_finsetSum _ (fun i _ ↦ (H i).1),by
    rw [integral_finsetSum _ (fun i _ ↦ (H i).1)]
    exact Finset.sum_eq_zero fun i _ ↦ (H i).2⟩

theorem local_stokes (u : Local U) (hk : IsCompact K) (he : K ⊆ U)
    (hu : ∀ z ∈ U, z ∉ K → evaluate U z u = 0) (l : Alg n →ₗ[ℂ] ℂ) :
    ∫ z in (U : Set (H n)), l (evaluate U z (d (direction U) u)) ∂MeasureTheory.volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ z ∉ U,l (evaluate U z (d (direction U) u)) = 0 from
      fun z hz ↦ by rw [← component_eval]; exact (Bidegree.component l (d (direction U) u)).property.2 z hz)]
  simp_rw [component_d]
  obtain ⟨hi,h₁⟩ := derived_integral u hk he hu .hol l
  obtain ⟨hj,h₂⟩ := derived_integral u hk he hu .anti l
  rw [integral_add hi hj,h₁,h₂,add_zero]

end ANNS.ChapterIII.Bidegree.FiberHodge
