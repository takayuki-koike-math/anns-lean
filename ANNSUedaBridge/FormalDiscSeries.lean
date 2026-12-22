module

public import ANNSUedaBridge.FormalDiscDense
public import ANNSUedaBridge.FormalAdicTower

/-! # ANNS IV.2.10. Identification with multivariate formal power series -/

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

open Tower
variable [Finite σ]

/-- The Taylor isomorphism is fixed by its polynomial restrictions. -/
def series : MvPowerSeries σ B ≃+* Tower.Limit D.ideal :=
  (ANNS.PowerSeriesCompletion.multivariate B σ).symm.toRingEquiv.trans
    ((Tower.identify (idealOfVars σ B)).trans D.dense.limitEquiv)

theorem series_level (t : MvPowerSeries σ B) (n : ℕ) :
    level D.ideal n (D.series t) =
      Tower.take D.ideal n (D.polynomials (t.truncTotal (n+1))) := by
  change D.dense.jet n (AdicCompletion.evalₐ (idealOfVars σ B) (n+1)
    ((ANNS.PowerSeriesCompletion.multivariate B σ).symm t)) = _
  rw [← D.dense.jet_take]
  rfl

theorem series_polynomial (p : MvPolynomial σ B) :
    D.series p.toMvPowerSeries = Tower.of D.ideal (D.polynomials p) := by
  rw [← ANNS.PowerSeriesCompletion.multivariate_of]
  unfold series
  let e := ANNS.PowerSeriesCompletion.multivariate B σ
  let q := AdicCompletion.of (idealOfVars σ B) (MvPolynomial σ B) p
  refine (congrArg ((Tower.identify (idealOfVars σ B)).trans D.dense.limitEquiv)
    (e.symm_apply_apply q)).trans ?_
  exact Tower.ext fun n => (congrArg (D.dense.jet n)
    (AdicCompletion.evalₐ_of (idealOfVars σ B) (n+1) p)).trans (D.dense.jet_take n p)

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
