module

public import ANNS.ChapterIII.PoleNeighborhood

/-! # ANNS III.2.94. Plurisubharmonic removal, necessity of the bound, and the exact limsup at every point. -/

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

open Removal

theorem lemma_2_94 (he : A.Pluripolar E) (hc : IsClosed E) (hu : A.PshOn u Eᶜ)
    (hb : BoundedAboveNear E u) :
    ∃ w : X → WithBot ℝ, A.PshOn w univ ∧ EqOn w u Eᶜ ∧
      (∀ x ∈ E, w x = limsup u (𝓝[Eᶜ] x)) ∧
      ∀ v : X → WithBot ℝ, A.PshOn v univ → EqOn v u Eᶜ → v = w := by
  have hp := psh_extension he hc hu hb
  refine ⟨extension E u,hp,outside hc hu,fun _ _ ↦ rfl,fun v hv hv' ↦ ?_⟩
  have h := he.determines isOpen_univ hv hp (fun z hz ↦
    (hv' hz.2).trans (outside hc hu hz.2).symm)
  exact funext fun z ↦ h (mem_univ z)

theorem Pluripolar.removable_iff (he : A.Pluripolar E) (hc : IsClosed E)
    (hu : A.PshOn u Eᶜ) :
    BoundedAboveNear E u ↔ ∃! w, A.PshOn w univ ∧ EqOn w u Eᶜ := by
  constructor
  · intro hb
    obtain ⟨w,hp,hw,_,h⟩ := lemma_2_94 he hc hu hb
    exact ⟨w,⟨hp,hw⟩,fun v hv ↦ h v hv.1 hv.2⟩
  rintro ⟨w,⟨hp,hw⟩,_⟩ x _
  obtain ⟨C,hC⟩ := bound_at (hp x trivial).upper
  exact ⟨C,eventually_nhdsWithin_iff.mpr (hC.mono fun z hz h ↦ (hw h).symm.le.trans hz)⟩

theorem Pluripolar.continuous_psh (he : A.Pluripolar E) (hc : IsClosed E)
    (hu : A.PshOn u Eᶜ) (h : Continuous u) : A.PshOn u univ := by
  have hb : BoundedAboveNear E u := by
    intro x _
    obtain ⟨C,hC⟩ := bound_at (h.upperSemicontinuous x)
    exact ⟨C,hC.filter_mono nhdsWithin_le_nhds⟩
  have ht : extension E u = u := by
    funext x
    let := mem_closure_iff_nhdsWithin_neBot.mp (he.dense_compl x)
    exact (h.continuousWithinAt (x := x) (s := Eᶜ)).tendsto.limsup_eq
  exact ht ▸ psh_extension he hc hu hb

end Atlas

end ANNS.ChapterIII.ComplexGeometry
