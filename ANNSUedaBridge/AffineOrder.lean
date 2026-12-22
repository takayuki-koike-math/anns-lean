module

public import ANNSUedaBridge.AffineUniform

/-! # ANNS V.4.10. Order one poles in arbitrary original trivializations. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open LinearPart
variable {L : HolBundle.Object A 1} {i j : J} {x : X} {y : Y}

namespace Presentation
variable {D : Presentation B J L}
variable {f : Y → ℝ} {C K : ℝ}

open FiberExpansion.Overlap
abbrev Panels (D : Presentation B J L) := Shrink (X := TopCat.of X) D.U

/-- Use the original coordinates throughout, including on overlaps. Any
finite shrinking works, with constants independent of the member. -/
def FirstOrder (D : Presentation B J L) (f : Y → ℝ) : Prop :=
  ∀ S : D.Panels, ∃ C : ℝ, 0 < C ∧
    ∀ i : S.Index, ∀ y : Y, D.π y ∈ closure (S.patch i : Set X) →
      let w := D.w (S.tag i) y
      C ≤ f y ∨ C ≤ ‖w‖ →
        w ≠ 0 ∧ ‖w⁻¹‖⁻¹ / C ≤ f y ∧ f y ≤ C * ‖w⁻¹‖⁻¹

theorem panels [CompactSpace X] [T2Space X] (D : Presentation B J L) :
    Nonempty D.Panels := shrink (X := TopCat.of X) D.cover

namespace Reduction
variable {t : D.Reduction} (p : Gauge t.unit)

theorem compact_bounds (hf : ∀ y, p.ψ y ≤ f y ∧ f y ≤ p.ψ y + K) {S : Set X}
    (hk : IsCompact S) (hi : S ⊆ D.U i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, D.π y ∈ S → PairBound C (f y) ‖D.w i y‖ := by
  let P := fun V : Set X => ∃ C : ℝ, 1 ≤ C ∧
    ∀ y, D.π y ∈ V → PairBound C (f y) ‖D.w i y‖
  refine hk.induction_on (p := P) ⟨1,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro s r e ⟨C,hC,hs⟩
    exact ⟨C,hC,fun y hy => hs y (e hy)⟩
  · rintro s r ⟨c,hc,hs⟩ ⟨d,_,hr⟩
    refine ⟨max c d,le_max_of_le_left hc,fun y hy => ?_⟩
    have hn := (p.nonneg y).trans (hf y).1
    exact hy.elim (fun e => (hs y e).mono hn (norm_nonneg _) (le_max_left _ _))
      (fun e => (hr y e).mono hn (norm_nonneg _) (le_max_right _ _))
  intro x hx
  obtain ⟨W,hW,h⟩ := near p hf (hi hx)
  exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,h⟩

theorem first [CompactSpace X] (hf : ∀ y, p.ψ y ≤ f y ∧ f y ≤ p.ψ y + K) :
    D.FirstOrder f := by
  intro S
  let := S.finite
  choose c _ hc using fun i : S.Index => compact_bounds p hf
    (S := closure (S.patch i : Set X)) isClosed_closure.isCompact (S.small i)
  obtain ⟨M,hM⟩ := (finite_range c).bddAbove
  let C := max 1 M
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨2*C,by linarith,fun i y hy => ?_⟩
  have hb := (hc i y hy).mono ((p.nonneg y).trans (hf y).1) (norm_nonneg _)
    ((hM (mem_range_self i)).trans (le_max_right 1 M))
  exact hb.pole hC

end Reduction
end Presentation

end
end ANNS.ChapterV.Affine
