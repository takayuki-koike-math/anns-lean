module

public import ANNS.ChapterI.FrechetOpenMapping
public import ANNS.ChapterIII.SerreSchwartzBounded

/-! # ANNS III.2.132. Finite nets with controlled lifts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4900
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]

theorem finite_approx {K : Set F} (h : TotallyBounded K) {V : Set F} (v : V ∈ 𝓝 0) :
    ∃ a : K → F, (range a).Finite ∧ ∀ x : K, x.val - a x ∈ V ∧ a x - x.val ∈ V := by
  classical
  have b : -V ∈ 𝓝 (0 : F) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa only [neg_zero] using v)
  obtain ⟨S,s,d⟩ := totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp h _ (inter_mem v b)
  have covers (x : K) : ∃ y ∈ S, x.val - y ∈ V ∧ y - x.val ∈ V := by
    obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (d x.property)
    obtain ⟨z,hz,e⟩ := mem_vadd_set.mp m
    change y + z = x.val at e
    refine ⟨y,hy,?_⟩
    rw [← e,add_sub_cancel_left,← neg_sub (y+z) y,add_sub_cancel_left]
    exact ⟨hz.1,mem_neg.mp hz.2⟩
  choose a ha t using covers
  exact ⟨a,s.subset (range_subset_iff.mpr ha),t⟩

omit [UniformSpace E] [IsUniformAddGroup E] [UniformSpace F] [IsUniformAddGroup F] in
theorem choose_small (π : E →+ F) (s : Surjective π) (V : Set E) :
    ∃ t : F → E, (∀ y, π (t y) = y) ∧ (∀ y ∈ π '' V, t y ∈ V) := by
  classical
  have h (y : F) : ∃ x, π x = y ∧ (y ∈ π '' V → x ∈ V) := by
    by_cases m : y ∈ π '' V
    · obtain ⟨x,a,b⟩ := m
      exact ⟨x,b,fun _ => a⟩
    obtain ⟨x,e⟩ := s y
    exact ⟨x,e,fun i => (m i).elim⟩
  choose t e d using h
  exact ⟨t,e,d⟩

end ANNS.ChapterIII.SupportDuality

