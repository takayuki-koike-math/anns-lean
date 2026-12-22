module

public import ANNS.ChapterIII.HullRadius

/-! # ANNS §2.10 and III.2.162. Cartan A and B under the nonextension criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1580000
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
open Oka.Stein Oka.Grauert Oka.Grauert.Convexity Metric Filter
variable {U V : Set (H n)} {z : H n}

theorem DomainOfHolomorphy.convex (h : DomainOfHolomorphy Ω) : DomainConvex Ω :=
  fun _ k => Radial.compact_hull h k

theorem domain_iff_holomorphy : DomainConvex Ω ↔ DomainOfHolomorphy Ω :=
  ⟨DomainConvex.holomorphy,DomainOfHolomorphy.convex⟩

theorem holomorphy_iff_weak : DomainOfHolomorphy Ω ↔ WeakExhaustion Ω :=
  domain_iff_holomorphy.symm.trans domain_iff_weak

theorem holomorphy_iff_strict : DomainOfHolomorphy Ω ↔ StrictExhaustion Ω :=
  domain_iff_holomorphy.symm.trans domain_iff_strict

theorem holomorphy_iff_stein : DomainOfHolomorphy Ω ↔ SteinSpace (model Ω) :=
  domain_iff_holomorphy.symm.trans domain_iff_stein

theorem domain_of_holomorphy (h : DomainOfHolomorphy Ω) (l : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M := domain h.convex l

theorem domain_compact_of_holomorphy (h : DomainOfHolomorphy Ω) (l : Coherent M) :
    CompactGeneration M := domain_compact h.convex l

end ANNS.ChapterIII.Cartan
