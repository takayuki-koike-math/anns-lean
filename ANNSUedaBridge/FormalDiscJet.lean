module

public import ANNSUedaBridge.FormalDiscSeries

/-! # ANNS IV.2.10. Truncation isomorphism and its compatibility with lower orders -/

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

open Tower ANNS.FormalPowerSeries
variable [Finite σ]

def truncation (n : ℕ) : MvPowerSeries σ B →+* Jet D.ideal n :=
  (level D.ideal n).comp D.series.toRingHom

theorem truncation_apply (n : ℕ) (t : MvPowerSeries σ B) :
    D.truncation n t = Tower.take D.ideal n (D.polynomials (t.truncTotal (n+1))) :=
  D.series_level t n

theorem truncation_onto (n : ℕ) : Surjective (D.truncation n) := by
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨D.series.symm (Tower.of D.ideal a),?_⟩
  change level D.ideal n (D.series _) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem truncation_kernel (n : ℕ) :
    RingHom.ker (D.truncation n) = variablesIdeal σ B ^ (n+1) := by
  ext t
  rw [RingHom.mem_ker,D.truncation_apply,Tower.take,Ideal.Quotient.eq_zero_iff_mem,
    ← D.orders,mem_pow_idealOfVars_iff',mem_variablesIdeal_pow_iff]
  exact forall_congr' fun d => forall_congr' fun hd => by rw [MvPowerSeries.coeff_truncTotal t hd]

def finite (n : ℕ) : Jet (variablesIdeal σ B) n ≃+* Jet D.ideal n :=
  (Ideal.quotEquivOfEq (D.truncation_kernel n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (D.truncation_onto n))

theorem finite_take (n : ℕ) (t : MvPowerSeries σ B) :
    D.finite n (Tower.take _ n t) = Tower.take D.ideal n (D.polynomials (t.truncTotal (n+1))) :=
  D.truncation_apply n t

theorem finite_compat {n m : ℕ} (e : m ≤ n) (z : Jet (variablesIdeal σ B) n) :
    lower D.ideal e (D.finite n z) = D.finite m (lower _ e z) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact compat (D.series a) e

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
