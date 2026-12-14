module

public import ANNS.ChapterI.HarmonicPole

/-! # I.8.66. A harmonic function diverging at every one of finitely many punctures. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

open InnerProductSpace
open scoped InnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (S : Finset E)
def punctured : Opens E := ⟨(S : Set E)ᶜ,S.finite_toSet.isClosed.isOpen_compl⟩

def potential (S : Finset E) (x : E) := ∑ a ∈ S,pole a x

theorem potential_smooth {x : E} (hx : x ∉ S) : ContDiffAt ℝ ∞ (potential S) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [show potential (∅ : Finset E)=(fun _ ↦ 0) from
      funext (fun _ ↦ by simp [potential])]
    exact contDiffAt_const
  | @insert a S ha ih =>
    have h₁ := pole_smooth (show x ≠ a from fun h ↦ hx (h.symm ▸ Finset.mem_insert_self _ _))
    have h₂ := ih (fun h ↦ hx (Finset.mem_insert_of_mem h))
    rw [show potential (insert a S)=pole a+potential S from
      funext (fun _ ↦ by simp [potential,Finset.sum_insert ha])]
    exact h₁.add h₂

variable [FiniteDimensional ℝ E]
theorem potential_harmonic {x : E} (hx : x ∉ S) : HarmonicAt (potential S) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show potential (∅ : Finset E)=(fun _ ↦ 0) from funext (fun _ ↦ by simp [potential])]
    exact harmonicAt_const _
  | @insert a S ha ih =>
    have h₁ := pole_harmonic (show x ≠ a from fun h ↦ hx (h.symm ▸ Finset.mem_insert_self _ _))
    have h₂ := ih (fun h ↦ hx (Finset.mem_insert_of_mem h))
    rw [show potential (insert a S)=pole a+potential S from
      funext (fun _ ↦ by simp [potential,Finset.sum_insert ha])]
    exact h₁.add h₂

omit [FiniteDimensional ℝ E] in
theorem potential_escape (hn : 2 ≤ Module.finrank ℝ E)
    {x : E} (hx : x ∈ S) {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x)) (hs : ∀ i,u i ∉ S) :
    Tendsto (fun i ↦ potential S (u i)) atTop atTop := by
  classical
  have hr : Tendsto (radius x ∘ u) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,Eventually.of_forall (fun i ↦ radius_positive (fun h ↦ hs i (h.symm ▸ hx)))⟩
    simpa [radius] using ((radius_smooth x).continuous.tendsto x).comp hu
  have he : Tendsto (fun i ↦ pole x (u i)) atTop atTop := (profile_limit hn).comp hr
  have hc := (potential_smooth (S.erase x) (Finset.notMem_erase x S)).continuousAt.tendsto.comp hu
  apply (he.atTop_add hc).congr
  intro i
  exact S.add_sum_erase (fun a ↦ pole a (u i)) hx

end ANNS.HarmonicGraph
