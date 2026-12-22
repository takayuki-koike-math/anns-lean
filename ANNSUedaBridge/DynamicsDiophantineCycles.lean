module

public import ANNSUedaBridge.DynamicsSubdiscs
public import ANNSUedaBridge.SmallCyclesUniversal

/-! # ANNS III.3.14–15. Diophantine rotations cannot satisfy the strong Cremer condition -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


open SmallCycles
variable {θ : ℝ}


open Polynomial

theorem monomial_normalized (μ : ℂ) (hd : 2 ≤ d) :
    Normalized ((X:ℂ[X])^d + C μ * X) d μ := by
  have ht : (C μ * X).degree < ((X : ℂ[X])^d).degree :=
    degree_lt_degree (by
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X];exact hd))
  have h : d ≠ 0 := by omega
  have h' : d - 1 ≠ 0 := by omega
  refine ⟨hd,(monic_X_pow d).add_of_left ht,?_,?_,?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt ht,natDegree_X_pow]
  · simp [h]
  simp [derivative_X_pow,h']

/-- The same multiplier would yield both a linearizing coordinate and
small periodic orbits for the monic polynomial μw + wᵈ. -/
theorem not_cremer (h : ANNS.ChapterI.Diophantine θ) (hd : 2 ≤ d) {A : ℝ} (ha : 1 < A) :
    ¬ Cremer d A (rot θ) := by
  intro he
  obtain ⟨_,s⟩ := Schroeder.divisors h
  obtain ⟨_,G,_,hg,hn⟩ := proposition_3_14 (monomial_normalized (rot θ) hd)
    (rot_norm _) s.nonresonant.2 ha he
  exact hn (siegel_germ G h hg)

theorem outside_universal (h : ANNS.ChapterI.Diophantine θ) : (θ : Angles) ∉ universal :=
  fun hu => not_cremer h le_rfl one_lt_two (hu.2 _ le_rfl _ one_lt_two)

end
end ANNS.ChapterIII.Dynamics
