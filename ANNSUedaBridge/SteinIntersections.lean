module

public import ANNSUedaBridge.SteinBoundary

/-! # ANNS IV.1.38. Finite nonempty intersections of chart domains. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

/-- Conditions stable under nonempty finite intersections. Each point of
the boundary has a global separating function on the open set. -/
def ChartDomain (U : Opens X) : Prop :=
  (∃ p : X,(U : Set X) ⊆ (chartAt (ℂ × ℂ) p).source) ∧
  IsCompact (closure (U : Set X)) ∧
    ∀ x ∈ closure (U : Set X),x ∉ U →
      ∃ g : X → ℂ,ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g U ∧ ContinuousAt g x ∧
        ∀ y ∈ U,‖g y‖ < ‖g x‖

namespace ChartDomain

theorem stein (h : ChartDomain U) : Panels.Stein U :=
  stein_of_boundary h.1.choose_spec h.2.1 h.2.2

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem small (h : ChartDomain U) : SecondCountableTopology U :=
  (coordinate_open h.1.choose_spec).isEmbedding.secondCountableTopology

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem intersection {ι : Type} (V : ι → Opens X) (t : Finset ι) (ht : t.Nonempty)
    (h : ∀ i ∈ t,ChartDomain (V i)) : ChartDomain (⨅ i : t,V i.val) := by
  let W := ⨅ i : t,V i.val
  have he (i : ι) (hi : i ∈ t) : W ≤ V i := iInf_le (fun j : t => V j.val) ⟨i,hi⟩
  obtain ⟨a,ha⟩ := ht
  obtain ⟨p,hp⟩ := (h a ha).1
  have hs : (W : Set X) ⊆ V a := he a ha
  refine ⟨⟨p,hs.trans hp⟩,(h a ha).2.1.of_isClosed_subset isClosed_closure (closure_mono hs),?_⟩
  intro x hx hn
  obtain ⟨i,hi,hx'⟩ : ∃ i ∈ t,x ∉ V i := by
    by_contra! ha
    apply hn
    change x ∈ ((⨅ i : t,V i.val : Opens X) : Set X)
    rw [Opens.coe_iInf]
    exact mem_iInter.mpr fun i => ha i i.property
  have hv : x ∈ closure (V i : Set X) := closure_mono (he i hi) hx
  obtain ⟨g,hg,hxg,hyg⟩ := (h i hi).2.2 x hv hx'
  exact ⟨g,hg.mono (he i hi),hxg,fun _ hy => hyg _ (he i hi hy)⟩

end ChartDomain
end Shrinking

end
end ANNS.ChapterIV.JetTopology
