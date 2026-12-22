module

public import ANNS.ChapterIII.CoherentOpenAcyclic
public import ANNS.ChapterIII.CoherentCechQuotient
public import ANNS.ChapterIII.CoherentSteinShrinking

/-! # III.2.174. Finite Leray pairs for the Čech complex from Chapter II -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology
open OrderedCech.Comparison Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying

variable (M)

theorem leray [CompactSpace X] (c : iSup U = ⊤) (s : ∀ i, SteinOpen X.A (U i)) :
    Leray (ab M) U := by
  refine ⟨c,?_⟩
  intro q t _ n hn
  exact TraceOpen.subsingleton (patch U t) (ab M) n
    (intersection_acyclic (M := M) s t n hn)

namespace SteinPair
variable [CompactSpace X] (P : SteinPair X)

theorem big_leray : Leray (ab M) P.large := leray M P.large_covers P.outer

theorem small_leray : Leray (ab M) P.small := leray M P.covers P.inner

theorem surjective (q : ℕ) :
    Function.Surjective (onH (ab M).obj P.refinement q) :=
  (onto_iff M P.refinement q).mp
    (Cech.bijective M P.refinement (big_leray M P) (small_leray M P) q).2

theorem finite_hausdorff (q : ℕ) :
    FiniteDimensional ℂ (Classes M P.small q) ∧ T2Space (Classes M P.small q) ∧
      closedBoundaries M P.small q :=
  Cech.shrinking M P.refinement P.shrinking q (surjective M P q)

end SteinPair

/-- This proof uses III.2.173 and a finite Stein shrinking, independently of the proper
direct image proof of Cartan–Serre. -/
theorem finite [CompactSpace X] (q : ℕ) :
    let _ := scalarModule M X.scalars q
    FiniteDimensional ℂ (derivedGroup M q) := by
  let _ := scalarModule M X.scalars q
  obtain ⟨P⟩ := stein_pair X
  let : FiniteDimensional ℂ (Classes M P.small q) := (SteinPair.finite_hausdorff M P q).1
  exact Module.Finite.equiv (derived M (SteinPair.small_leray M P) q)

/-- This holds for any finite Leray cover, which need not itself consist of Stein opens. -/
theorem quotient_derived [CompactSpace X] [Finite ι] (u : Leray (ab M) U) (q : ℕ) :
    closedBoundaries M U q ∧ T2Space (Classes M U q) ∧ HasQuotientTopology M u q :=
  quotient M u q (finite M q)

end ANNS.ChapterIII.SectionTopology.Cech

