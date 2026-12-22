module

public import ANNSUedaBridge.FormalDiscJet

/-! # ANNS IV.2.10. Taylor expansion, coordinates and the constant term -/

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

def expansion : A →+* MvPowerSeries σ B :=
  D.series.symm.toRingHom.comp (Tower.of D.ideal)

theorem series_expansion (a : A) :
    D.series (D.expansion a) = Tower.of D.ideal a :=
  D.series.apply_symm_apply _

theorem expansion_polynomial (p : MvPolynomial σ B) :
    D.expansion (D.polynomials p) = p.toMvPowerSeries :=
  D.series.injective ((D.series_expansion _).trans (D.series_polynomial p).symm)

theorem expansion_incl (b : B) :
    D.expansion (D.incl b) = MvPowerSeries.C b := by
  simpa only [polynomials,eval₂Hom_C,coe_C] using D.expansion_polynomial (C b)

theorem expansion_w (i : σ) :
    D.expansion (D.w i) = MvPowerSeries.X i := by
  simpa only [polynomials,eval₂Hom_X',coe_X] using D.expansion_polynomial (X i)

theorem expansion_order (a : A) (n : ℕ) :
    D.expansion a ∈ variablesIdeal σ B ^ (n+1) ↔ a ∈ D.ideal ^ (n+1) := by
  rw [← D.truncation_kernel,RingHom.mem_ker]
  change level D.ideal n (D.series _) = 0 ↔ _
  rw [D.series_expansion]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem expansion_constant (a : A) :
    MvPowerSeries.constantCoeff (D.expansion a) = D.constant a := by
  have h := (D.expansion_order (a - D.incl (D.constant a)) 0).mpr (by
    rw [zero_add,pow_one,ideal,← D.kernel,RingHom.mem_ker,map_sub,D.split,sub_self])
  rw [zero_add,pow_one,variablesIdeal_eq_kernel,RingHom.mem_ker,
    map_sub,D.expansion_incl,map_sub,MvPowerSeries.constantCoeff_C,sub_eq_zero] at h
  exact h

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
