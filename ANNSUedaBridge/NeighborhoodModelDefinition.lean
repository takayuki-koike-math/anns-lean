module

public import ANNSUedaBridge.FormalAdicReduced
public import ANNS.ChapterIII.ExtendedOperations
public import ANNS.ChapterIII.OpenFactorization
public import ANNS.ChapterIII.SubspaceMap
public import ANNS.ChapterIII.ComplexSpaceMaps

/-! # ANNS IV.1.1–6. Analytic neighborhood models and their centers, pp. 587–588 -/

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

/-- Definition IV.1.1. The ambient space is reduced. The analytic ideal
need not be radical, and the center need not be compact. -/
structure ANM where
  X : LocRingSpC
  complex : IsComplexSpace X
  reduced : Reduced X
  I : DefiningIdeal X
  coherent : I.IsCoherent

namespace ANM

variable (A : ANM)

/-- Support of the marked quotient. -/
abbrev support : Set A.X.space := A.I.support

/-- By the analytic Nullstellensatz this has the radical of the given
ideal at each stalk and exactly the same support. -/
abbrev radical : DefiningIdeal A.X := FormalSpace.reducedIdeal A.I

/-- Definition IV.1.2. The reduced center. -/
abbrev center := A.radical.object

theorem radical_coherent : A.radical.IsCoherent :=
  FormalSpace.reduced_coherent A.complex A.coherent

theorem radical_at (p : A.X.space) : A.radical.atPoint p = (A.I.atPoint p).radical :=
  FormalSpace.reduced_at A.complex A.coherent p

theorem radical_support : A.radical.support = A.support :=
  FormalSpace.reduced_support A.coherent

theorem center_reduced : Reduced A.center := by
  apply A.radical.reduced_iff.mpr
  intro p
  rw [radical_at]
  exact Ideal.radical_isRadical _

theorem center_complex : IsComplexSpace A.center :=
  (proposition_2_36 A.complex).2 A.radical A.radical_coherent

end ANM
end
end ANNS.ChapterIV