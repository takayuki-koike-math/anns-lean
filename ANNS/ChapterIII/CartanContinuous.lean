module

public import ANNS.ChapterIII.ExhaustionStabilization
public import ANNS.ChapterIII.CartanHolomorphy

/-! # ANNS §2.10 and III.2.162 with a merely continuous plurisubharmonic exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}

def ContinuousExhaustion (Ω : Opens (H n)) : Prop := ∃ v : H n → ℝ, Smoothing.Data Ω v

theorem WeakExhaustion.continuous (h : WeakExhaustion Ω) : ContinuousExhaustion Ω := by
  obtain ⟨v,k,p,e⟩ := h
  exact ⟨v,k.continuousOn,p,e⟩

theorem ContinuousExhaustion.strict (h : ContinuousExhaustion Ω) : StrictExhaustion Ω :=
  h.elim fun _ a => a.strict_exhaustion

theorem domain_iff_continuous : DomainConvex Ω ↔ ContinuousExhaustion Ω :=
  ⟨fun h => (domain_iff_weak.mp h).continuous,fun h => h.strict.weak.convex⟩

theorem holomorphy_iff_continuous : DomainOfHolomorphy Ω ↔ ContinuousExhaustion Ω :=
  domain_iff_holomorphy.symm.trans domain_iff_continuous

theorem continuous_iff_stein : ContinuousExhaustion Ω ↔ SteinSpace (model Ω) :=
  domain_iff_continuous.symm.trans domain_iff_stein

theorem domain_of_continuous (h : ContinuousExhaustion Ω) (l : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M :=
  domain (domain_iff_continuous.mpr h) l

theorem domain_compact_of_continuous (h : ContinuousExhaustion Ω) (l : Coherent M) :
    CompactGeneration M :=
  domain_compact (domain_iff_continuous.mpr h) l

end ANNS.ChapterIII.Cartan
