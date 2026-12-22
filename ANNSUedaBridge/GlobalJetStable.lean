module

public import ANNSUedaBridge.GlobalJetFinite

/-! # ANNS IV.6.7. Stabilization of images of global units under truncation. -/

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

theorem unit_down (h : m ≤ n) (s : Space C n) :
    IsUnit (down C h s) ↔ IsUnit s := by
  refine ⟨fun hu => jet_unit s (fun p => ?_),fun hu => hu.map (truncate C h ⊤)⟩
  have a := (hu.map ((pointValue (E := ℂ × ℂ) C m p.val).comp (ev p.val m))).ne_zero
  change pointValue C m p.val (ev p.val m (down C h s)) ≠ 0 at a
  rw [ev_down,pointValue_truncate] at a
  exact a

def images (C : Set X) (m : ℕ) : ℕ →o (Submodule ℂ (Space C m))ᵒᵈ where
  toFun k := OrderDual.toDual (LinearMap.range (down C (Nat.le_add_right m k)))
  monotone' := by
    intro k l h
    change LinearMap.range (down C (Nat.le_add_right m l)) ≤
      LinearMap.range (down C (Nat.le_add_right m k))
    rintro s ⟨t,rfl⟩
    exact ⟨down C (Nat.add_le_add_left h m) t,down_comp _ _ _⟩

/-- Stabilization on units, by finite-dimensionality on the full rings.
Being a unit is detected on the reduced center. -/
theorem stable (m : ℕ) (hf : FiniteDimensional ℂ (Space C m)) :
    ∃ N, ∃ hm : m ≤ N, ∀ n (hn : N ≤ n) (u : Space C N), IsUnit u →
      ∃ v : Space C n, IsUnit v ∧ down C (hm.trans hn) v = down C hm u := by
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes (images C m)
  refine ⟨m+k,Nat.le_add_right _ _,?_⟩
  intro n hn u hu
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc] at hl
  subst n
  have e : LinearMap.range (down C (Nat.le_add_right m k)) =
      LinearMap.range (down C (Nat.le_add_right m (k+l))) :=
    congrArg OrderDual.ofDual (hk _ (Nat.le_add_right k l))
  have a : down C (Nat.le_add_right m k) u ∈
      LinearMap.range (down C (Nat.le_add_right m (k+l))) := by
    rw [← e]
    exact LinearMap.mem_range_self _ _
  obtain ⟨v,hv⟩ := a
  refine ⟨v,(unit_down (Nat.le_add_right m (k+l)) v).mp ?_,hv⟩
  rw [hv]
  exact (unit_down _ u).mpr hu

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
