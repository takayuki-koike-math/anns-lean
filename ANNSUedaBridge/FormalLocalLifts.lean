module

public import ANNSUedaBridge.FormalReduction

/-! # ANNS IV.6.15, arbitrary dimension. Local nowhere-vanishing lifts through the support -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

variable {a : Frame P J n}

/-- The lifting equation is imposed over the support only. -/
structure Lift (a : Frame P J n) (i : I) where
  V : Opens X
  le : V ≤ P.U i
  f : X → ℂ
  hol : ∀ y ∈ V,L.Good f y
  ne : ∀ y ∈ V,f y ≠ 0
  represents : ∀ (y : X) (hy : y ∈ J.support) (hv : y ∈ V),
    proj J n y (germ L y f) = (a.val i y hy (le hv)).val

theorem Lift.value {i : I} (t : Lift a i) (hy : x ∈ J.support) (hx : x ∈ t.V) :
    t.f x = a.eval i x hy (t.le hx) :=
  (residue_proj hy n (t.hol x hx)).symm.trans (congrArg (residue hy n) (t.represents x hy hx))

theorem Frame.near (a : Frame P J n) (i : I) (hx : x ∈ J.support) (hi : x ∈ P.U i) :
    ∃ t : Lift a i,x ∈ t.V := by
  obtain ⟨V,f,v,k,h,r⟩ := a.lift i x hx hi
  let T : Opens X := ⟨V ∩ f ⁻¹' ({0} : Set ℂ)ᶜ,
    (show ContinuousOn f V from fun y hy => (h y hy).continuousAt.continuousWithinAt).isOpen_inter_preimage
      V.isOpen isClosed_singleton.isOpen_compl⟩
  have b : f x = a.eval i x hx hi :=
    (residue_proj hx n (h x v)).symm.trans (congrArg (residue hx n) (r x hx v))
  refine ⟨⟨T,fun _ l => k l.1,f,fun y l => h y l.1,fun _ l => l.2,
    fun y hy l => r y hy l.1⟩,v,?_⟩
  exact fun he => a.nonzero i hx hi (b.symm.trans he)

theorem Frame.finite (a : Frame P J n) (c : IsCompact J.support) (h : P.Covers J.support) :
    ∃ (K : Type) (_ : Finite K) (i : K → I) (t : ∀ k,Lift a (i k)),
      ∀ x ∈ J.support,∃ k,x ∈ (t k).V := by
  choose i hi using fun x : J.support => h x.val x.property
  choose u hu using fun x : J.support => a.near (i x) x.property (hi x)
  obtain ⟨s,hs⟩ := c.elim_finite_subcover (fun x => ((u x).V : Set X)) (fun x => (u x).V.isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  refine ⟨↥s,inferInstance,fun k => i k.val,fun k => u k.val,fun x hx => ?_⟩
  obtain ⟨k,hk,m⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨k,hk⟩,m⟩

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
