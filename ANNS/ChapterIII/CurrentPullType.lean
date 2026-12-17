module

public import ANNS.ChapterIII.CurrentPull

/-! # ANNS III.1, p.373. No off-bidegree coefficients appear under pullback -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

theorem current_coord_zero (h : Biholomorphic F G U V) (T : Current V) {v : Alg n}
    (hv : ofType p q v) {j k : ℕ} (J : Index j n) (K : Index k n) (hne : (j,k) ≠ (p,q)) :
    component ((exteriorBasis n).coord (code J K)) (pullCurrent h (T ⊗ₜ[ℂ] v)) = 0 := by
  apply ContinuousLinearMap.ext
  intro φ
  have he : weightMap h v ((exteriorBasis n).coord (code J K)) φ = 0 := by
    apply test_ext
    intro y hy
    have hz := LinearMap.mem_ker.mp (outside_degree hne J K (back_type (hol F (G y)) hv))
    rw [readCoeff_apply,smul_eq_mul,mul_one] at hz
    rw [weightMap_apply _ _ _ _ hy,Module.Basis.coord_apply,hz,mul_zero,zero_mul]
    rfl
  rw [component_current,he,map_zero]
  rfl

theorem pullCurrent_mem (h : Biholomorphic F G U V) {T : Field (Current V) n}
    (ht : T ∈ forms (Current V) n p q) : pullCurrent h T ∈ forms (Current U) n p q := by
  refine (show forms (Current V) n p q ≤ Submodule.comap (pullCurrent h) (forms (Current U) n p q)
    from ?_) ht
  apply Submodule.span_le.mpr
  rintro _ ⟨a,r,s,rfl⟩
  have hv : ofType p q (word .hol r * word .anti s) := pure_mem _ _ _
  rw [SetLike.mem_coe,Submodule.mem_comap,← component_expansion (pullCurrent h (a ⊗ₜ[ℂ] (word .hol r * word .anti s)))]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨j,k,J,K,rfl⟩ := exterior_decode i
  by_cases he : (j,k) = (p,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [← monomial_basis]
    exact pure_mem _ _ _
  · rw [current_coord_zero h a hv J K he,zero_tmul]
    exact Submodule.zero_mem _

theorem pullCurrent_type (h : Biholomorphic F G U V) (T : Field (Current V) n) :
    pullCurrent h T ∈ forms (Current U) n p q ↔ T ∈ forms (Current V) n p q := by
  refine ⟨fun ht ↦ ?_,pullCurrent_mem h⟩
  exact (pullCurrent_cancel h.symm T) ▸ pullCurrent_mem h.symm ht

end ANNS.ChapterIII.Bidegree
