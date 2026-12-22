module

public import ANNSUedaBridge.FormalDiscOrder

/-! # ANNS IV.2.10. Analytic division agrees with monomial division on polynomials -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open Function MvPolynomial
open FormalPrinciple.Change
variable {σ A B : Type} [CommRing A] [CommRing B]

namespace Block

variable (D : Block σ A B)

theorem fix (i : σ) (p : MvPolynomial σ B) (h : ∀ d ∈ p.support, d i = 0) :
    D.zeroAt i (D.polynomials p) = D.polynomials p := by
  rw [p.as_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [polynomials,eval₂Hom_monomial,map_mul,D.coefficients,Finsupp.prod,map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have e : j ≠ i := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) (h d hd)
  rw [map_pow,D.other i j e]

theorem fix_mod (i : σ) (p : MvPolynomial σ B) :
    D.zeroAt i (D.polynomials (p.modMonomial (Finsupp.single i 1))) =
      D.polynomials (p.modMonomial (Finsupp.single i 1)) := by
  apply D.fix
  intro d hd
  by_contra e
  exact (mem_support_iff.mp hd)
    (coeff_modMonomial_of_le p (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr e)))

theorem poly_div (i : σ) (p : MvPolynomial σ B) :
    D.polynomials p - D.zeroAt i (D.polynomials p) =
      D.w i * D.polynomials (p.divMonomial (Finsupp.single i 1)) := by
  have t := congrArg D.polynomials (divMonomial_add_modMonomial_single p i)
  rw [map_add,map_mul,polynomials,eval₂Hom_X'] at t
  change D.w i * D.polynomials _ + D.polynomials _ = D.polynomials p at t
  rw [← t,map_add,map_mul,D.vanish,zero_mul,zero_add,D.fix_mod,add_sub_cancel_right]

theorem div_mem (i : σ) {n : ℕ} {p : MvPolynomial σ B}
    (hp : D.polynomials p ∈ D.ideal ^ (n+1)) :
    D.polynomials (p.divMonomial (Finsupp.single i 1)) ∈ D.ideal ^ n := by
  obtain ⟨b,hb,e⟩ := D.diff_pow i n _ hp
  have w := D.regular i ((D.poly_div i p).symm.trans e)
  exact w.symm ▸ hb

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
