module

public import ANNS.ChapterIII.RealFrameVolume

/-! # ANNS III.2.96. Equality with the normalized top coefficient on every complex p-frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

theorem paired_density (w : Alg p) :
    evaluate (paired p) w = (2 : ℂ)^p * density p w := by
  refine exterior_induction (fun t ↦ evaluate (paired p) t = (2 : ℂ)^p * density p t)
    ?_ ?_ ?_ ?_ w
  · intro i j J K
    by_cases h : (p,p) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [full_monomial,map_smul,map_smul,evaluate_volume,density_volume]
      simp only [smul_eq_mul]
      ring
    have hi : i ≤ p := by simpa using Fintype.card_le_of_injective J J.injective
    have hj : j ≤ p := by simpa using Fintype.card_le_of_injective K K.injective
    have hne : i + j ≠ p * 2 := by
      intro he
      exact h (Prod.ext (show p = i by omega) (show p = j by omega))
    rw [density_zero (basis_type J K) h,mul_zero,monomial,word,word,ιMulti_mul_ιMulti]
    exact evaluate_other _ _ hne
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,mul_add]
  · intro c x hx
    rw [map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul]
    ring

theorem complex_density (L : H p →L[ℂ] H n) (w : Alg n) :
    realize (p * 2) w (fun i ↦ L (paired p i)) =
      (2 : ℂ)^p * density p (back (LinearMap.toMatrix' L.toLinearMap) w) := by
  rw [realize_pull L (paired p),realize_apply,paired_density]

theorem other_degree (L : H p →L[ℂ] H n) {w : Alg n} (h : ofType m k w)
    (hd : (p,p) ≠ (m,k)) :
    realize (p * 2) w (fun i ↦ L (paired p i)) = 0 := by
  rw [complex_density,density_zero (back_type _ h) hd,mul_zero]

end ANNS.ChapterIII.Bidegree.Frame
