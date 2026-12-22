module

public import ANNS.ChapterIII.DiagonalPowerArrangements

/-! # Simultaneous diagonal equations and their traces on a singular level -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

namespace DiagonalPower
open ComplexGeometry.AnalyticGeometry

variable {I : Type} [Fintype I] {n : I → ℕ} {m : ℕ} {V : Set (I → ℂ)}

/-- An affine complex equation, including a constant equation. -/
def level (a : I → ℂ) (c : ℂ) : Set (I → ℂ) := {x | (∑ i, a i * x i) = c}

theorem level_flat (a : I → ℂ) (c : ℂ) : Flat (level a c) := by
  let f : (I → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑ i, a i * x i
      map_add' := by intro x y; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro b x
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm .. }
  refine ⟨(LinearMap.ker f).restrictScalars ℝ,?_⟩
  intro x hx y
  change f x = c at hx
  change f y = c ↔ f (y - x) = 0
  rw [map_sub,hx,sub_eq_zero]

/-- This is a conclusion on the ambient domain, including a triangulation
of the chosen level and all the indicated intersections inside it. -/
theorem ambient_system (hv : IsOpen V) (hn : ∀ i, 0 < n i)
    (a : I → ℂ) (c : ℂ) (b : Fin m → I → ℂ) (d : Fin m → ℂ) :
    Triangulates {x : V | (∑ i, a i * x.val i ^ n i) = c}
      (fun j => {x : V | (∑ i, a i * x.val i ^ n i) = c ∧
        (∑ i, b j i * x.val i ^ n i) = d j}) := by
  let F : Option (Fin m) → Set (I → ℂ) := fun j =>
    j.elim (level a c) (fun k => level (b k) (d k))
  have hf : ∀ j, Flat (F j) := by
    rintro (_|j)
    · exact level_flat _ _
    exact level_flat _ _
  obtain ⟨_,T,ht⟩ := domain_cells hv.isOpenEmbedding_subtypeVal hn hf (locallyFinite_of_finite _)
  have hc := (proper hn).continuous.comp (continuous_subtypeVal (p := (· ∈ V)))
  have hs (j) : OnFaces T ((power n ∘ Subtype.val) ⁻¹' F j) :=
    ht _ ((hf j).closed.preimage hc) (Detected.test _)
  exact (hs none).triangulates (fun j => (hs none).inter (hs (some j)))
    (fun _ _ hx => hx.1)

/-- The same equations as a separate statement on the level itself,
with the trace conditions imposed on that space. -/
theorem intrinsic_system (hv : IsOpen V) (hn : ∀ i, 0 < n i)
    (a : I → ℂ) (c : ℂ) (b : Fin m → I → ℂ) (d : Fin m → ℂ) :
    let S := {x : V | (∑ i, a i * x.val i ^ n i) = c}
    Triangulates (univ : Set S) (fun j => {x : S | (∑ i, b j i * x.val.val i ^ n i) = d j}) := by
  let F : Option (Fin m) → Set (I → ℂ) := fun j =>
    j.elim (level a c) (fun k => level (b k) (d k))
  have hf : ∀ j, Flat (F j) := by
    rintro (_|j)
    · exact level_flat _ _
    exact level_flat _ _
  have hc := (proper hn).continuous.comp (continuous_subtypeVal (p := (· ∈ V)))
  obtain ⟨_,T,ht⟩ := trace_cells hv.isOpenEmbedding_subtypeVal hn hf (locallyFinite_of_finite _)
    ((hf none).closed.preimage hc) (Detected.test none)
  exact (OnFaces.univ (T := T)).triangulates (fun j => ht (some j)) (fun _ => subset_univ _)

end DiagonalPower
end ANNS.ChapterIII.Triangulations
