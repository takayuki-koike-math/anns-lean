module

public import ANNSUedaBridge.Koike410Chart

/-! # ANNS V.4.10. Using uniform absolute little-o in the rigidity assertion -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y C : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L} {e : Y → C} {r : C → ℝ}
open Plurisubharmonic AnalyticGeometry

namespace InfinityCharts
variable (h : InfinityCharts D e r)
include h

/-- The two-sided uniform condition in ANNS implies the one-sided local
hypothesis of the maximum principle in the original affine coordinates. -/
theorem below {u : Y → ℝ} (hs : LittleOAtInfinity e r u) :
    D.BelowFirst (Plane.ofReal u) := by
  intro x
  obtain ⟨i,hi⟩ := D.covers x
  obtain ⟨a,b,ha,_,hw⟩ := h.estimates hi
  refine ⟨i,hi,?_⟩
  intro ε he
  obtain ⟨V,hV,hz,hv⟩ := hs (ε*a) (mul_pos he ha)
  obtain ⟨W,hW,R,_,hR⟩ := hw V hV hz
  refine ⟨W,hW,R,?_⟩
  intro y hy hr
  obtain ⟨h₀,hl,_⟩ := hR y hy hr
  have hp : 0 < r (e y) := pos_of_mul_pos_left (ha.trans_le hl) (norm_nonneg _)
  apply WithBot.coe_le_coe.mpr
  refine (le_abs_self _).trans (le_of_mul_le_mul_right ?_ hp)
  calc
    |u y| * r (e y) ≤ ε*a := hv y h₀
    _ ≤ ε * (r (e y) * ‖D.w i y‖) := mul_le_mul_of_nonneg_left hl he.le
    _ = _ := by ring

/-- Rigidity on a smaller punctured neighborhood for a real-valued
function in the notation of the original theorem. -/
theorem constant [T2Space C] [CompactSpace C] (he : Topology.IsEmbedding e)
    (hr : D.Rigidity) {V : Set C} (ho : IsOpen V) (hz : (range e)ᶜ ⊆ V)
    {u : Y → ℝ} (hu : B.PshOn (Plane.ofReal u) (e ⁻¹' V)) (hs : LittleOAtInfinity e r u) :
    ∃ W : Set C, IsOpen W ∧ (range e)ᶜ ⊆ W ∧ W ⊆ V ∧
      ∃ a : ℝ, ∀ y, e y ∈ W → u y = a := by
  obtain ⟨W,hw,hz',hV,m,hm⟩ := hr he ho hz hu (h.below hs)
  refine ⟨W,hw,hz',hV,?_⟩
  by_cases h₀ : m = ⊥
  · refine ⟨0,fun y hy => False.elim ?_⟩
    exact WithBot.coe_ne_bot ((hm y hy).trans h₀)
  obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp h₀
  refine ⟨a,fun y hy => ?_⟩
  exact le_antisymm (WithBot.coe_le_coe.mp (hm y hy).le) (WithBot.coe_le_coe.mp (hm y hy).ge)

end InfinityCharts

end
end ANNS.ChapterV.Affine
