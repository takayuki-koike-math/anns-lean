module

public import ANNS.ChapterIII.UedaComponentCover
public import ANNS.ChapterIII.UedaFiniteDimension
public import ANNS.ChapterIII.UedaQuotientLength

/-! # ANNS III.2.204. Finite component group and a choice of distance across components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
    (φ : Class X ℝ →ₗ[ℝ] E)

abbrev Components (X : TopCat.{0}) :=
  (Class X Torus) ⧸ (onClass X turn).range

theorem finite_quotient {P : Type} [Finite P] (p : H → P) (f : G →+ H)
    (h : ∀ x y, p x = p y → ∃ u, f u = x - y) : Finite (H ⧸ f.range) := by
  let g : P → H ⧸ f.range := fun t =>
    if k : ∃ x, p x = t then QuotientAddGroup.mk k.choose else QuotientAddGroup.mk 0
  have hs : Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    have k : ∃ a, p a = p x := ⟨x,rfl⟩
    obtain ⟨u,hu⟩ := h k.choose x k.choose_spec
    refine ⟨p x,?_⟩
    dsimp only [g]
    rw [dite_eq_left k]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨u,hu⟩
  exact Finite.of_surjective g hs

include A in
theorem finite_components : Finite (Components X) := by
  obtain ⟨P,hP,p,_,_,h⟩ :=
    finite_partition A (0 : Class X ℝ →ₗ[ℝ] ℝ)
  apply finite_quotient p (onClass X turn)
  intro x y e
  obtain ⟨u,hu,_⟩ := h x y e
  exact ⟨u,hu⟩

include A in
theorem bounded_lifts :
    ∃ M : ℝ, ∀ x : Class X ℝ, ∃ y : Class X ℝ,
      onClass X turn y = onClass X turn x ∧ ‖φ y‖ ≤ M := by
  obtain ⟨P,hP,p,B,_,h⟩ := finite_partition A φ
  let q : Class X ℝ → P := p ∘ onClass X turn
  let r (t : P) := if k : ∃ x, q x = t then k.choose else 0
  have e (x : Class X ℝ) : q (r (q x)) = q x := by
    have k : ∃ y, q y = q x := ⟨x,rfl⟩
    dsimp only [r]
    rw [dite_eq_left k]
    exact k.choose_spec
  obtain ⟨L,hL⟩ := (Set.finite_range (fun t : P => ‖φ (r t)‖)).bddAbove
  refine ⟨B + L,fun x => ?_⟩
  let t := q x
  obtain ⟨u,hu,hb⟩ := h (onClass X turn x) (onClass X turn (r t)) (e x).symm
  refine ⟨u + r t,by rw [map_add,hu,sub_add_cancel],?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add hb (hL ⟨t,rfl⟩))

include A in
theorem exists_larger : ∃ D, Larger φ D := by
  obtain ⟨M,h⟩ := bounded_lifts A φ
  refine ⟨M + 1,fun x => ?_⟩
  obtain ⟨y,e,hb⟩ := h x
  rw [← quotient_image φ 0,← e]
  exact lt_of_le_of_lt ((quotient_le φ 0 y).trans hb) (lt_add_one _)

include A in
theorem distance_data :
    ∃ (n : ℕ) (e : Class X ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (D : ℝ),
      Larger e.toLinearMap D := by
  obtain ⟨n,⟨e⟩⟩ := has_coordinates A
  exact ⟨n,e,exists_larger A e.toLinearMap⟩

end ANNS.ChapterIII.UedaEstimate.Cech
