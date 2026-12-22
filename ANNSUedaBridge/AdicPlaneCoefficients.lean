module

public import ANNSUedaBridge.AdicPlaneIdeal

/-! # ANNS IV.2.20. Tests of finite congruence by the coefficient germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open ANNS.HolomorphicGerm
abbrev Jets (z : ℂ) := Limit (J.atPoint (point z))

attribute [local instance] CommonDomain.transverse_complete

theorem finite_iff (z : ℂ) (n : ℕ) (x y : Jets z) :
    level _ n x = level _ n y ↔
      ∀ m ≤ n, PowerSeries.coeff m (expand z x) = PowerSeries.coeff m (expand z y) := by
  rw [← (comparison z).jet_injective n |>.eq_iff]
  change (comparison z).jetEquiv n (level _ n x) =
    (comparison z).jetEquiv n (level _ n y) ↔ _
  rw [← (comparison z).finite,← (comparison z).finite]
  change take (CommonDomain.transverse 0) n (expand z x) =
    take (CommonDomain.transverse 0) n (expand z y) ↔ _
  rw [Ideal.Quotient.eq,CommonDomain.transverse,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff,map_sub,sub_eq_zero]

theorem expand_analytic {z : ℂ} (h : point z ∈ U) (s : atlas.Ring U) :
    expand z (of _ (germAt R h s)) =
      expansion (Oka.germAt (Atlas.extend s) (point z) (regular s h)) := by
  rw [expand_of,chart_germ]

theorem expand_section {z : ℂ} (h : point z ∈ U) {f : E → ℂ}
    (q : AnalyticOnNhd ℂ f U) :
    expand z (of _ (germAt R h (sectionOf q))) = expansion (Oka.germAt f (point z) (q _ h)) :=
  (expand_of _ _).trans (congrArg expansion ((at_germ h (sectionOf q)).trans (of_regular h q)))

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
