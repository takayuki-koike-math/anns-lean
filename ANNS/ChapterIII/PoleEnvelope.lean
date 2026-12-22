module

public import ANNS.ChapterIII.PoleFamilyBounds

/-! # ANNS III.2.94. The regularized envelope agrees with the given function off the singular set and with its limsup everywhere. -/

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

theorem envelope_psh (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (ho : IsOpen U)
    (hp : A.PshOn φ U) (he : ∀ y ∈ U, y ∈ E → φ y = ⊥)
    (hn : ∀ y ∈ U, φ y ≤ 0) (hb : ∀ y ∈ U, cut E u y ≤ C) :
    A.PshOn (envelope (family E u φ)) U :=
  proposition_2_86 ho (locally_bounded ho hn hb) (family_psh hc hu ho hp he hb)

theorem envelope_off (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (ho : IsOpen U)
    (hp : A.PshOn φ U) (he : ∀ y ∈ U, y ∈ E → φ y = ⊥) (hφ : NontrivialComponents U φ)
    (hn : ∀ y ∈ U, φ y ≤ 0) (hb : ∀ y ∈ U, cut E u y ≤ C) :
    EqOn (envelope (family E u φ)) u (U \ E) := by
  have hd := ho.sdiff hc
  have hw : A.PshOn (envelope (family E u φ)) (U \ E) :=
    fun _ hy ↦ envelope_psh hc hu ho hp he hn hb _ hy.1
  refine hw.unique_coords (fun _ hy ↦ hu _ hy.2) hd fun x _ ↦ ⟨_,A.admits_chart x,A.mem x,?_⟩
  have hi := (hp.integrable_coords ho hφ (A.admits_chart x) volume).2
  have hs : coordsOn (A.chart x) (U \ E) ⊆ coordsOn (A.chart x) U :=
    fun _ hy ↦ ⟨hy.1,hy.2.1⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hi,
    ae_restrict_mem (open_coords (A.chart x) hd).measurableSet] with y hy hy'
  exact recover hc hu ho hn hb hy'.2 hy

theorem envelope_eq (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (ho : IsOpen U)
    (hp : A.PshOn φ U) (he : ∀ y ∈ U, y ∈ E → φ y = ⊥) (hφ : NontrivialComponents U φ)
    (hn : ∀ y ∈ U, φ y ≤ 0) (hb : ∀ y ∈ U, cut E u y ≤ C) :
    EqOn (envelope (family E u φ)) (extension E u) U := by
  rw [extension_reg]
  intro x hx
  apply le_antisymm
  · have hc' : BoundedAt (cut E u) x :=
      ⟨C,(ho.eventually_mem hx).mono fun y hy ↦ hb y hy⟩
    apply le_reg hc'
    intro b h
    apply reg_le
    filter_upwards [ho.mem_nhds hx,h] with y hy hy'
    exact ciSup_le (fun t ↦ (family_le (hn y hy) E u t).trans hy')
  apply least (envelope_psh hc hu ho hp he hn hb x hx).upper
  filter_upwards [ho.mem_nhds hx] with y hy
  by_cases h : y ∈ E
  · simp [cut_in h]
  exact (cut_out h).le.trans_eq (envelope_off hc hu ho hp he hφ hn hb ⟨hy,h⟩).symm

end Removal

end Atlas

end ANNS.ChapterIII.ComplexGeometry
