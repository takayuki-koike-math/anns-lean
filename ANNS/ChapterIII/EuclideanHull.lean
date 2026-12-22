module

public import ANNS.ChapterIII.StrongCompleteStein
public import ANNS.ChapterIII.CartanDomain
public import ANNS.ChapterIII.StrictPull

/-! # ANNS §2.10 and III.2.162. The two holomorphic hulls of an open set -/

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

/-- Every global function in the presentation of III.1.41 has a representative
    with identical values in the locally ringed space of III.2.3. -/
theorem from_domain (s : Coeff (holomorphicSheaf Ω) ⊤) :
    ∃ t : Sections (model Ω).space ⊤, ∀ x : Ω,
      (model Ω).value ⟨x,trivial⟩ t = Oka.AnalyticSheaf.sectionValue ⟨x,trivial⟩ s := by
  let f := Oka.AnalyticSheaf.functionOfSection Ω ⊤ (E := H n) s
  let t : (Atlas.domain Ω).Ring ⊤ :=
    ⟨fun x => f x.val.val,(Atlas.domain_section_iff _).mpr
      ⟨f,Oka.AnalyticSheaf.functionOfSection_analytic Ω ⊤ s,fun _ => rfl⟩⟩
  refine ⟨t,fun x => (Atlas.value t ⟨x,trivial⟩).trans ?_⟩
  exact Oka.AnalyticSheaf.functionOfSection_value Ω ⊤ s ⟨x,trivial⟩

theorem to_domain (s : Sections (model Ω).space ⊤) :
    ∃ t : Coeff (holomorphicSheaf Ω) ⊤, ∀ x : Ω,
      Oka.AnalyticSheaf.sectionValue ⟨x,trivial⟩ t = (model Ω).value ⟨x,trivial⟩ s := by
  let a : (Atlas.domain Ω).Ring ⊤ := s
  obtain ⟨f,h,e⟩ := (Atlas.domain_section_iff a.val).mp a.property
  refine ⟨Oka.AnalyticSheaf.sectionOfAnalytic Ω ⊤ f ?_,fun x => ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact h _ ⟨y,hy,rfl⟩
  · exact (e ⟨x,trivial⟩).trans (Atlas.value a ⟨x,trivial⟩).symm

theorem euclidean_hull (K : Set Ω) :
    HolomorphicHull (model Ω) K = (Oka.Stein.manifold (H n) Ω).hull K := by
  ext x
  constructor
  · intro h s r b
    obtain ⟨t,e⟩ := from_domain (Ω := Ω) s
    exact (congrArg norm (e x)) ▸ h t r (fun y j => by rw [e]; exact b y j)
  · intro h s r b
    obtain ⟨t,e⟩ := to_domain (Ω := Ω) s
    rw [← e]
    exact h t r (fun y j => by change ‖Oka.AnalyticSheaf.sectionValue ⟨y,trivial⟩ t‖ ≤ r; rw [e]; exact b y j)

/-- The usual compact hull condition agrees with Steinness of the
    Euclidean model. Separation follows without a connectedness assumption. -/
theorem domain_iff_stein : DomainConvex Ω ↔ SteinSpace (model Ω) := by
  constructor
  · intro h
    refine ⟨fun K k => ?_,?_⟩
    · rw [euclidean_hull]
      exact h K k
    · intro x y d
      obtain ⟨s,b⟩ := (domain_stein h).separate x y d
      obtain ⟨t,e⟩ := from_domain (Ω := Ω) s
      exact ⟨t,by rw [e,e]; exact b⟩
  · intro h K k
    have t := h.1 K k
    rw [euclidean_hull] at t
    exact t

end ANNS.ChapterIII.Cartan

