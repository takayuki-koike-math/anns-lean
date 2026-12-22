module

public import ANNS.ChapterIII.ContactExclusion

/-! # ANNS §2.10. Boundary localization, the distance criterion and Cartan A and B -/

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

open Boundary

/-- Pseudoconvexity near each boundary point, using the equivalent
    holomorphic convexity formulation on the intersection. -/
def LocallyPseudoconvex (Ω : Opens (H n)) : Prop :=
  ∀ p ∈ frontier (Ω : Set (H n)), ∃ V : Opens (H n), p ∈ V ∧ DomainConvex (Ω ⊓ V)

theorem DomainConvex.local_boundary (h : DomainConvex Ω) : LocallyPseudoconvex Ω :=
  fun _ _ => ⟨⊤,trivial,by rwa [inf_top_eq]⟩

theorem LocallyPseudoconvex.no_contact (h : LocallyPseudoconvex Ω) : NoContact Ω := by
  intro z F b
  obtain ⟨V,i,p⟩ := h _ b.at_frontier
  exact b.impossible i p

theorem domain_iff_no_contact : DomainConvex Ω ↔ NoContact Ω :=
  ⟨fun h => h.local_boundary.no_contact,
    fun h => domain_iff_continuous.mpr (continuous_exhaustion h.psh)⟩

theorem domain_iff_log_distance : DomainConvex Ω ↔ Psh Ω (Plane.ofReal (barrier Ω)) :=
  ⟨fun h => h.local_boundary.no_contact.psh,
    fun h => domain_iff_continuous.mpr (continuous_exhaustion h)⟩

theorem domain_iff_local : DomainConvex Ω ↔ LocallyPseudoconvex Ω :=
  ⟨DomainConvex.local_boundary,fun h => domain_iff_no_contact.mpr h.no_contact⟩

theorem DomainConvex.inter {V : Opens (H n)} (h : DomainConvex Ω) (k : DomainConvex V) :
    DomainConvex (Ω ⊓ V) := by
  apply domain_iff_no_contact.mpr
  intro z F b
  have e (U : Opens (H n)) (p : DomainConvex U) (i : Ω ⊓ V ≤ U) : F z ∈ U := by
    by_contra d
    apply (domain_iff_no_contact.mp p) (z := z) (F := F)
    refine ⟨d,b.analytic,?_,?_⟩
    · obtain ⟨c,t,j⟩ := b.gap
      exact ⟨c,t,j.mono fun _ q => q.trans i⟩
    · obtain ⟨D,r,a,t,j⟩ := b.inward
      exact ⟨D,r,a,t,j.mono fun _ q s u => i (q s u)⟩
  exact b.hit ⟨e _ h inf_le_left,e _ k inf_le_right⟩

theorem domain_of_local (h : LocallyPseudoconvex Ω) (l : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M := domain (domain_iff_local.mpr h) l

theorem domain_of_log_distance (h : Psh Ω (Plane.ofReal (barrier Ω))) (l : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M := domain (domain_iff_log_distance.mpr h) l

end ANNS.ChapterIII.Cartan
