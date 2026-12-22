module

public import ANNSUedaBridge.AnalyticNeighborhoodProposition
public import ANNSUedaBridge.FormalSpaceJetMap
public import ANNSUedaBridge.FiniteJetComplex

/-! # ANNS IV.2.1, 3. Powers of the image ideals of a representative -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

open JetStage
variable {m n : ℕ}

theorem extend_power (f : T ⟶ R) (I : DefiningIdeal R) (n : ℕ) :
    extendIdeal f (powerIdeal I n) = powerIdeal (extendIdeal f I) n := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [extended_stalk,power_at,power_at,extended_stalk,Ideal.map_pow]

/-- Power the given ideals before evaluating either map. -/
theorem Respects.power {I : DefiningIdeal R} {J : DefiningIdeal S}
    {a : T ⟶ R} {f : T ⟶ S} (h : Respects I J a f) (n : ℕ) :
    Respects (powerIdeal I n) (powerIdeal J n) a f := by
  rw [Respects,below_pulls,extend_power]
  exact pulls_power ((below_pulls _ _ _).mp h) n

theorem Rep.respects_power (f : Rep A B) (n : ℕ) :
    Respects (thick A.I n) (thick B.I n) (A.X.inclusion f.dom) f.map :=
  f.respects.power (n+1)

/-- Definition IV.2.1. The closed analytic subspace cut out by the
(n+1)-st power of the specified ideal. -/
abbrev jet (A : ANM) (n : ℕ) : CpxSp :=
  CpxSp.ofSpace (thick A.I n).object (jet_complex A.complex A.coherent n)

abbrev jetIn (A : ANM) (n : ℕ) : (A.jet n).obj ⟶ A.X :=
  (thick A.I n).inclusionMap

theorem jet_support (A : ANM) (n : ℕ) :
    (thick A.I n).support = A.radical.support := by
  rw [thick_support,radical_support]

theorem jet_centered (A : ANM) (n : ℕ) : A.Centered (A.jetIn n) := by
  intro p
  exact (thick_support A.I n).le p.property

theorem jet_kills (A : ANM) (n : ℕ) : (thick A.I n).Vanishes (A.jetIn n) :=
  IteratedQuotient.vanishes_self _

theorem act_kills_jet (f : A ⟶ B) (n : ℕ) :
    (thick B.I n).Vanishes (act f (A.jetIn n) (A.jet_centered n)) :=
  ((act_respects f (A.jet_centered n)).power (n+1)).kills (A.jet_kills n)

end ANM
end
end ANNS.ChapterIV