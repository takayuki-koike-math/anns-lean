module

public import ANNS.ChapterIII.LeviBoundaryCriterion

/-! # ANNS §2.10 and III.2.162. Levi pseudoconvexity and the Oka–Cartan theorems -/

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

open Boundary Hypersurface Filter
open scoped ComplexOrder

theorem domain_iff_levi (r : RegularBoundary Ω) : DomainConvex Ω ↔ LeviPseudoconvex Ω :=
  ⟨fun h => levi_iff.mpr ⟨r,h⟩,LeviPseudoconvex.convex⟩

theorem holomorphy_iff_levi (r : RegularBoundary Ω) :
    DomainOfHolomorphy Ω ↔ LeviPseudoconvex Ω :=
  domain_iff_holomorphy.symm.trans (domain_iff_levi r)

theorem local_iff_levi (r : RegularBoundary Ω) :
    LocallyPseudoconvex Ω ↔ LeviPseudoconvex Ω :=
  domain_iff_local.symm.trans (domain_iff_levi r)

theorem strict_iff_levi (r : RegularBoundary Ω) :
    StrictExhaustion Ω ↔ LeviPseudoconvex Ω :=
  domain_iff_strict.symm.trans (domain_iff_levi r)

theorem weak_iff_levi (r : RegularBoundary Ω) :
    WeakExhaustion Ω ↔ LeviPseudoconvex Ω :=
  domain_iff_weak.symm.trans (domain_iff_levi r)

theorem levi_of_smooth (r : ∀ x ∈ frontier (Ω : Set (H n)), ∃ ρ : H n → ℝ,
    Defining.Defines (frontier (Ω : Set (H n))) ⊤ ρ x ∧
      (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) ∧ ∀ u ∈ tangent ρ x, 0 ≤ form ρ x u u) :
    LeviPseudoconvex Ω := by
  intro x hx
  obtain ⟨ρ,d,j,k⟩ := r x hx
  exact ⟨ρ,Side.of_smooth d j,k⟩

theorem domain_of_levi (h : LeviPseudoconvex Ω) (l : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M := domain h.convex l

theorem domain_compact_of_levi (h : LeviPseudoconvex Ω) (l : Coherent M) :
    CompactGeneration M := domain_compact h.convex l

end ANNS.ChapterIII.Cartan
