module

public import ANNS.ChapterIII.NadelWeighted

/-! # ANNS III.2.135. Global sections coincide with globally represented locally square-integrable currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable (hφ : Fundamental.Metric.PshExhaustion A φ) (ha : IncreasesTo g a s)
    {τ : P.CurrentForm ⊤ p q}

include hφ ha in
theorem weighted_top : Weighted g h s τ ↔ HasLocalMass g h s τ := by
  refine ⟨fun ht => ?_,?_⟩
  · choose W i f hw hf hm hd using fun x => ht x trivial
    obtain ⟨D,hD,hc⟩ := isLindelof_univ.elim_countable_subcover
      (fun x => (W x : Set X)) (fun x => (W x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
    have := hD.to_subtype
    let V : D → Opens X := fun j => W j.val
    let F := fun j : D => f j.val
    have hv (x : X) : ∃ j : D, x ∈ V j := by
      obtain ⟨i,hj,h⟩ := mem_iUnion₂.mp (hc (mem_univ x))
      exact ⟨⟨i,hj⟩,h⟩
    have hr (j : D) : RegularCoefficients g h (F j) :=
      regular_locally g h ha (hf _) (hm _)
    have he (i j : D) : ∀ᵐ x ∂(dV g).restrict ((V i ⊓ V j : Opens X) : Set X),
        F i x = F j x :=
      describes_unique g h (hr i) (hr j)
        (describes_restrict g h (hd i.val) (show V i ⊓ V j ≤ V i from inf_le_left))
        (describes_restrict g h (hd j.val) (show V i ⊓ V j ≤ V j from inf_le_right))
    obtain ⟨w,hw⟩ := paste_fields g h V hv F he
    have hw₁ := measurable_paste g h V hv F hw fun i => hf i.val
    have hw₂ := mass_paste g h V hv F hw fun i => hm i.val
    obtain ⟨T,hT⟩ := local_realization g h hφ ha hw₁ hw₂
    have hreg := regular_locally g h ha hw₁ hw₂
    have heq : T = τ := by
      apply agree_top V hv
      intro i
      exact describes_ext g h
        (same_describes g h hreg (hr i) (describes_restrict g h hT le_top) (hw i))
        (hd i.val)
    exact ⟨w,hw₁,hw₂,heq ▸ hT⟩
  · rintro ⟨f,hf,hm,hd⟩
    exact represented_weighted g h hf hm hd

theorem global_exact (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) {T : P.CurrentForm ⊤ n (q+1)}
    (ht : Weighted g h s T) (hz : P.currentDbar ⊤ n (q+1) T = 0) :
    ∃ U, Weighted g h s U ∧ P.currentDbar ⊤ n q U = T := by
  obtain ⟨a,δ,ha⟩ := reg hg ⟨φ,hφ⟩ hc hp hs
  obtain ⟨U,hu,hU⟩ := solve_current g h hg hφ hc hp hs reg
    ((weighted_top g h hφ ha.increases).mp ht) hz
  exact ⟨U,(weighted_top g h hφ ha.increases).mpr hu,hU⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
