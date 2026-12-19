module

public import ANNS.ChapterIII.FiniteLelongCoordinates
public import ANNS.ChapterIII.LelongNowhereDense

/-! # ANNS III.2.103. Every positive upper level of a current on a Riemann surface is locally finite -/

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

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

namespace Potential

theorem level_locally_finite (h : A.Pure 1) (S : Global A) {c : ℝ}
    (hc : 0 < c) (x : X) : ∃ V ∈ 𝓝 x,(V ∩ level S c).Finite := by
  obtain ⟨P,rfl⟩ : ∃ P : Data A,P.toGlobal = S := Quotient.exists_rep S
  have hp : 0 < 2 * Real.pi := by positivity
  have ht := ((P.valid x).local (h.admitted x)).valid (mem_coords (h.mem x) (P.center x))
  obtain ⟨V,hv,hf⟩ := chart_finite ht (div_pos hc hp)
  let e := h.coord x
  refine ⟨(e ⁻¹' V ∩ e.source) ∩ (P.domain x : Set X),
    inter_mem (inter_mem ((e.continuousAt (h.mem x)) hv) (e.open_source.mem_nhds (h.mem x)))
    ((P.domain x).isOpen.mem_nhds (P.center x)),(hf.image e.symm).subset ?_⟩
  rintro y ⟨⟨⟨hy,hy'⟩,hd⟩,he⟩
  change c ≤ currentNumber P.toGlobal y at he
  rw [P.lelong_eq x hd,lelong_chart (h.admitted x) hy'] at he
  exact ⟨e y,⟨hy,(div_le_iff₀' hp).mpr he⟩,e.left_inv hy'⟩

end Potential

end Atlas
end ANNS.ChapterIII.ComplexGeometry
