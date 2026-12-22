module

public import ANNSUedaBridge.FormalCylinderFiniteRead

/-! # ANNS IV.2.10. Gluing finite-order coefficients without a Stein assumption -/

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
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

open ANNS.FormalPowerSeries
variable {m n : ℕ}

theorem regular_expansion {x : V} (v : regular (along (addr V) r) x) :
    JetRegular (addr V) x
      (fun z => (block d r).expansion (read (along (addr V) r) x z v)) := by
  intro m
  refine ⟨v,Eventually.of_forall fun z => ?_⟩
  exact (congrArg (level _ m) ((block d r).series_expansion _)).symm

theorem low_regular (s : FiniteSec V r n) (T : V → PS r (G d))
    (hT : ∀ z, (block d r).truncation n (T z) = atJet z r n s)
    (a : Index r) (ha : a.degree ≤ n) (x : V) :
    (fun z => (T z).coeff a) ∈ regular (addr V) x := by
  obtain ⟨v,hv⟩ := finite_rep s x
  apply regular_congr (coefficient_regular (addr_cont V) (regular_expansion v) a)
  filter_upwards [hv] with z hz
  apply same_coeff ha
  exact (congrArg (level _ n) ((block d r).series_expansion _)).trans
    (hz.trans (hT z).symm)

theorem glue_low (s : FiniteSec V r n) (T : V → PS r (G d))
    (hT : ∀ z, (block d r).truncation n (T z) = atJet z r n s) (a : Index r) :
    ∃ q : HolRing V, ∀ z, readSection V z q = if a.degree ≤ n then (T z).coeff a else 0 := by
  by_cases h : a.degree ≤ n
  · simp only [ite_eq_left h]
    exact realize_section _ (low_regular s T hT a h)
  · exact ⟨0,fun z => (map_zero _).trans (ite_eq_right h).symm⟩

/-- One may take the lift to be a polynomial of total degree at most n. -/
theorem polynomial_lift (s : FiniteSec V r n) :
    ∃ q : Series V r, projectionJet V r n q = s ∧
      ∀ a : Index r, n < a.degree → q.coeff a = 0 := by
  choose T hT using fun z : V => (block d r).truncation_onto n (atJet z r n s)
  choose q hq using glue_low s T hT
  refine ⟨q,finite_ext fun z => ?_,fun a h => ?_⟩
  · rw [at_projection,← hT z,trunc_eq_iff]
    exact fun a ha => (hq a z).trans (ite_eq_left ha)
  · exact readSection_ext fun z =>
      (hq a z).trans ((ite_eq_right (not_le.mpr h)).trans (map_zero _).symm)

theorem projection_onto (V : Opens U) (r n : ℕ) :
    Surjective (projectionJet V r n) := by
  intro s
  obtain ⟨q,h,_⟩ := polynomial_lift s
  exact ⟨q,h⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
