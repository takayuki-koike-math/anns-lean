module

public import ANNS.ChapterIII.PoleLimsup

/-! # ANNS III.2.94. Adding a barrier and setting minus infinity along the closed set. -/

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

theorem fill_off (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (hp : A.PshOn φ U) :
    A.PshOn (cut E u + φ) (U \ E) := by
  refine PshOn.add ?_ (fun _ hx ↦ hp _ hx.1)
  exact fun y hy ↦ (hu y hy.2).congr
    ((hc.isOpen_compl.eventually_mem hy.2).mono fun _ hz ↦ (cut_out hz).symm)

theorem fill_psh (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (ho : IsOpen U)
    (hp : A.PshOn φ U) (he : ∀ y ∈ U, y ∈ E → φ y = ⊥)
    (hb : ∀ y ∈ U, cut E u y ≤ C) : A.PshOn (cut E u + φ) U := by
  have hf := fill_off hc hu hp
  have hz (z : X) (h : z ∈ E) : (cut E u + φ) z = ⊥ := by simp [cut_in h]
  apply psh_of_finite ho
  · intro x hx
    by_cases h : x ∈ E
    · have ht := ((psh_constant A U (C : WithBot ℝ)).add hp).upper x hx
      intro d hd
      rw [hz x h] at hd
      have hv : ((fun _ : X ↦ (C:WithBot ℝ)) + φ) x < d := by
        simpa [he _ hx h] using hd
      filter_upwards [ht d hv,self_mem_nhdsWithin] with y hy hy'
      exact lt_of_le_of_lt (add_le_add (hb y hy') le_rfl) hy
    exact (hf x ⟨hx,h⟩).upper.upperSemicontinuousWithinAt U
  exact fun z hy hn ↦ hf z ⟨hy,fun h ↦ hn (hz _ h)⟩

abbrev Parameter := Set.Ioi (0:ℝ)

def family (E : Set X) (u φ : X → WithBot ℝ) (t : Parameter) :=
  cut E u + scale t.val ∘ φ

theorem family_psh (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (ho : IsOpen U)
    (hp : A.PshOn φ U) (he : ∀ y ∈ U, y ∈ E → φ y = ⊥)
    (hb : ∀ y ∈ U, cut E u y ≤ C) (t : Parameter) :
    A.PshOn (family E u φ t) U := by
  apply fill_psh hc hu ho (hp.scale_pos t.property) _ hb
  intro y hy h
  simp [he y hy h,scale]

end Removal

end Atlas

end ANNS.ChapterIII.ComplexGeometry
