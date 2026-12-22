module

public import ANNSUedaBridge.FormalDiscDivision

/-! # ANNS IV.2.10. Detection of total degree by normal-coordinate order -/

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

theorem coeff_eq_zero (n : ℕ) (p : MvPolynomial σ B) (h : D.polynomials p ∈ D.ideal ^ n)
    (d : σ →₀ ℕ) (hd : d.degree < n) : p.coeff d = 0 := by
  induction n generalizing d p with
  | zero => exact False.elim (Nat.not_lt_zero _ hd)
  | succ n ih =>
    by_cases e : d = 0
    · subst d
      have k : D.polynomials p ∈ D.ideal := Ideal.pow_le_self n.succ_ne_zero h
      rw [← constantCoeff_eq,← D.poly_constant]
      exact RingHom.mem_ker.mp (D.kernel.symm ▸ k)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr e
    have hi' : Finsupp.single i 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    obtain ⟨q,rfl⟩ := exists_add_of_le hi'
    rw [← coeff_divMonomial]
    apply ih _ (D.div_mem i h)
    rw [map_add,Finsupp.degree_single] at hd
    omega

theorem map_power (n : ℕ) :
    ((idealOfVars σ B) ^ n).map D.polynomials = D.ideal ^ n := by
  rw [Ideal.map_pow,D.poly_map]

theorem orders (n : ℕ) (p : MvPolynomial σ B) :
    p ∈ (idealOfVars σ B) ^ n ↔ D.polynomials p ∈ D.ideal ^ n := by
  refine ⟨fun h => ?_,fun h => (mem_pow_idealOfVars_iff' n p).mpr (D.coeff_eq_zero n p h)⟩
  rw [← D.map_power n]
  exact Ideal.mem_map_of_mem _ h

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
