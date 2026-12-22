module

public import ANNS.ChapterIII.OkaFirst
public import ANNS.ChapterIII.CartanCohomology
public import Oka.SteinDomains

/-! # ANNS III.2.162. Oka–Cartan on a domain, using the holomorphic convexity condition of §2.10 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open Coherence ANNS.ChapterII Set
variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}

/-- The compact hull criterion of §2.10, using the global sections from III.1.41.
No Levi boundary or plurisubharmonic exhaustion condition is implicit here. -/
def DomainConvex (Ω : Opens (Fin n → ℂ)) : Prop :=
  ∀ K : Set Ω, IsCompact K → IsCompact {x : Ω |
    ∀ (s : Coeff (holomorphicSheaf Ω) ⊤) (r : ℝ),
      (∀ z ∈ K, ‖Oka.AnalyticSheaf.sectionValue ⟨z,trivial⟩ s‖ ≤ r) →
        ‖Oka.AnalyticSheaf.sectionValue ⟨x,trivial⟩ s‖ ≤ r}

theorem domain_convex_iff :
    DomainConvex Ω ↔ Oka.Stein.HolomorphicallyConvex (Fin n → ℂ) Ω := by
  unfold Oka.Stein.HolomorphicallyConvex
  simp_rw [← Oka.Stein.hull_eq]
  rfl

theorem domain_stein (a : DomainConvex Ω) :
    Oka.Stein.IsStein (Oka.Stein.manifold (Fin n → ℂ) Ω) :=
  Oka.Stein.domain_stein (domain_convex_iff.mp a)

/-- A finite tuple works on a neighbourhood of any given compact set. -/
theorem domain_compact (a : DomainConvex Ω) (h : Coherent M) :
    CompactGeneration M := by
  let := Ω.isOpen.isLocallyClosed.locallyCompactSpace
  apply compact_generation (Oka.Stein.manifold (Fin n → ℂ) Ω).trivialThickening
    (domain_stein a) h

/-- III.2.162 (A) and (B). The open set need not be connected. -/
theorem domain (a : DomainConvex Ω) (h : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M := by
  let := Ω.isOpen.isLocallyClosed.locallyCompactSpace
  exact ab (Oka.Stein.manifold (Fin n → ℂ) Ω).trivialThickening (domain_stein a) h

end ANNS.ChapterIII.Cartan

