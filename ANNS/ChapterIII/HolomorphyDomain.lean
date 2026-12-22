module

public import ANNS.ChapterIII.DomainNonextension

/-! # ANNS §2.10. Nonextension on every component over a boundary neighbourhood -/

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

/-- The first condition of §2.10. The component of the intersection
    is specified by any of its points. -/
def DomainOfHolomorphy (Ω : Opens (H n)) : Prop :=
  ∀ U : Set (H n), IsOpen U → IsConnected U → (U ∩ frontier (Ω : Set (H n))).Nonempty →
    ∀ z ∈ U ∩ (Ω : Set (H n)), ∃ f : H n → ℂ, AnalyticOnNhd ℂ f Ω ∧
      ¬∃ g : H n → ℂ, AnalyticOnNhd ℂ g U ∧
        EqOn g f (connectedComponentIn (U ∩ (Ω : Set (H n))) z)

theorem component_at_boundary (o : IsOpen U) (c : IsConnected U)
    (b : (U ∩ frontier (Ω : Set (H n))).Nonempty)
    (i : z ∈ U ∩ (Ω : Set (H n))) :
    ∃ x ∈ U, x ∈ closure (connectedComponentIn (U ∩ (Ω : Set (H n))) z) ∧ x ∉ Ω := by
  let F := U ∩ (Ω : Set (H n))
  let V := connectedComponentIn F z
  have m : z ∈ V := mem_connectedComponentIn i
  have d : V ⊆ F := connectedComponentIn_subset _ _
  have t : closure V ∩ F ⊆ V := by
    have e := (show _root_.IsPreconnected V from isPreconnected_connectedComponentIn).subset_closure
      (show V ⊆ closure V ∩ F from subset_inter subset_closure d) inter_subset_left
    exact e.subset_connectedComponentIn ⟨subset_closure m,i⟩ inter_subset_right
  by_contra! hn
  have q : U ⊆ V := c.isPreconnected.subset_of_closure_inter_subset
    (o.inter Ω.isOpen).connectedComponentIn ⟨z,i.1,m⟩
    (fun x h => t ⟨h.1,h.2,hn x h.2 h.1⟩)
  obtain ⟨x,p,a⟩ := b
  rw [Ω.isOpen.frontier_eq] at a
  exact a.2 (d (q p)).2

theorem DomainConvex.holomorphy (h : DomainConvex Ω) : DomainOfHolomorphy Ω := by
  intro U o c b z i
  obtain ⟨x,p,a,d⟩ := component_at_boundary o c b i
  obtain ⟨f,k,t⟩ := h.nonextension ((connectedComponentIn_subset _ _).trans inter_subset_right)
    o p a d
  exact ⟨f,k,by rintro ⟨g,u,e⟩; exact t ⟨g,u.continuousOn,e⟩⟩

theorem WeakExhaustion.holomorphy (h : WeakExhaustion Ω) : DomainOfHolomorphy Ω :=
  h.convex.holomorphy

end ANNS.ChapterIII.Cartan
