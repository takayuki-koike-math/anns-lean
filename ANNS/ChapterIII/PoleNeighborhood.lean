module

public import ANNS.ChapterIII.PoleEnvelope

/-! # ANNS III.2.94. Shrinking and normalizing a pluripolar witness without losing nontriviality. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

open Plurisubharmonic.Envelope

namespace Removal

variable {C b : ℝ}

theorem barrier_window (he : A.Pluripolar E) (hb : BoundedAboveNear E u) (hx : x ∈ E) :
    ∃ (U : Set X) (φ : X → WithBot ℝ) (C : ℝ),
      IsOpen U ∧ x ∈ U ∧ A.PshOn φ U ∧ (∀ y ∈ U, y ∈ E → φ y = ⊥) ∧
      NontrivialComponents U φ ∧ (∀ y ∈ U, φ y ≤ 0) ∧ (∀ y ∈ U, cut E u y ≤ C) := by
  obtain ⟨W,p,ho,hc,hy,hp,hn,ht⟩ := he x
  obtain ⟨d,hd⟩ := bound_at (hp x hy).upper
  obtain ⟨C,hC⟩ := hb x hx
  rw [eventually_nhdsWithin_iff] at hC
  obtain ⟨V,hv,hc',hx',hs⟩ := A.connected_nhds
    (inter_mem (ho.mem_nhds hy) (hd.and hC))
  have hw : V ⊆ W := hs.trans inter_subset_left
  have hq : A.PshOn p V := fun _ h ↦ hp _ (hw h)
  let φ := p + fun _ : X ↦ (↑(-d) : WithBot ℝ)
  refine ⟨V,φ,C,hv,hx',hq.add (psh_constant _ _ _),?_,?_,?_,?_⟩
  · intro y hz h
    simp [φ,ht y (hw hz) h]
  · obtain ⟨y,hz,h⟩ := finite_window hp ho (nontrivial_of_connected hc.isPreconnected hn)
      hy (hv.mem_nhds hx')
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h
    exact nontrivial_of_connected hc'.isPreconnected ⟨y,hz,by simp [φ,← ha]⟩
  · intro y hz
    refine (add_le_add ((hs hz).2.1) le_rfl).trans_eq ?_
    rw [← WithBot.coe_add,add_neg_cancel]
    rfl
  intro y hz
  by_cases h : y ∈ E
  · exact (cut_in h).le.trans bot_le
  rw [cut_out h]
  exact (hs hz).2.2 h

theorem psh_extension (he : A.Pluripolar E) (hc : IsClosed E)
    (hu : A.PshOn u Eᶜ) (hb : BoundedAboveNear E u) :
    A.PshOn (extension E u) univ := by
  intro x _
  by_cases hx : x ∈ E
  · obtain ⟨W,p,C,ho,hy,hp,ht,hn,hz,hC⟩ := barrier_window he hb hx
    exact (envelope_psh hc hu ho hp ht hz hC).congr ho
      (envelope_eq hc hu ho hp ht hn hz hC) _ hy
  exact (hu x hx).congr
    ((outside hc hu).symm.eventuallyEq_of_mem (hc.isOpen_compl.mem_nhds hx))

end Removal

end Atlas

end ANNS.ChapterIII.ComplexGeometry
