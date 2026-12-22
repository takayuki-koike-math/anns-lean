module

public import ANNSUedaBridge.FrameRaise

/-! # ANNS IV.8.7. Surjectivity between finite orders by subtraction of homogeneous terms. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable (A : System C J Ω) (s : layer C k)
variable [T2Space X] (h : interior C = ∅) (hc : IsCompact C)
    (hr : ReducedAnalyticCurve C)

include h hc hr

/-- An order-n coordinate system suffices to lift *every* global jet of order
at most n to order n. No formal triviality assumption is needed at this step. -/
theorem onto (ha : A.Order n) (hn : 0 < n) (hm : m ≤ n) :
    Surjective (down C hm) := by
  induction m with
  | zero =>
    intro u
    exact ⟨lift hr hc n u,down_zero hr hc n u⟩
  | succ m ih =>
    intro u
    let k := Nat.le_succ m
    obtain ⟨v,hv⟩ := ih (k.trans hm) (down C k u)
    have he : u - down C hm v ∈ layer C (m+1) := by
      rw [layer_succ,LinearMap.mem_ker,map_sub,down_comp,hv,sub_self]
    obtain ⟨t,ht⟩ := raise_term A ⟨_,he⟩ h hc hr ha hn hm
    refine ⟨t+v,?_⟩
    rw [map_add,ht]
    exact sub_add_cancel _ _

theorem onto_units (ha : A.Order (n+1)) : Surjective (unitRestriction C n) := by
  intro u
  obtain ⟨v,hv⟩ := onto A h hc hr ha (Nat.succ_pos _) (Nat.le_succ n) u.val
  have hu : IsUnit v := (unit_down (Nat.le_succ _) _).mp (hv.symm ▸ u.isUnit)
  exact ⟨hu.unit,Units.ext hv⟩

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
