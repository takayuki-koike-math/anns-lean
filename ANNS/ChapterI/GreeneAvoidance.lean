module

public import ANNS.ChapterI.GreeneRoomCover
public import ANNS.ChapterI.GreeneProjection

/-! # Avoiding simultaneous levels by finite-dimensional Hausdorff dimension
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

open Module
variable {ι : Type*} {n : ℕ}

def restrictParameters (s : Finset ι) (u : ι → ℝ) : s → ℝ := fun i ↦ u i

theorem dense_parameters (s : Finset ι) {W : Set (s → ℝ)} (h : Dense W) :
    Dense (restrictParameters s ⁻¹' W) := by
  classical
  intro u
  let g : (s → ℝ) → ι → ℝ := fun z i ↦ if hi : i ∈ s then z ⟨i,hi⟩ else u i
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [g,dite_eq_left hi]
      exact continuous_apply _
    · simp only [g,dite_eq_right hi]
      exact continuous_const
  have hu : g (restrictParameters s u) = u := by
    funext i
    by_cases hi : i ∈ s <;> simp [g,hi,restrictParameters]
  have ht : g '' W ⊆ restrictParameters s ⁻¹' W := by
    rintro _ ⟨z,hz,rfl⟩
    have he : restrictParameters s (g z) = z :=
      funext fun i ↦ by simp [g,restrictParameters,i.property]
    rwa [mem_preimage,he]
  apply closure_mono ht
  rw [← hu]
  exact image_closure_subset_closure_image hc ⟨_,h (restrictParameters s u),rfl⟩

theorem avoid_level (s : Finset ι) (hs : n < s.card) {T : Set (Chart n)}
    (hk : IsCompact T) {a : Chart n → s → ℝ} (ha : DifferentiableOn ℝ a T) :
    (restrictParameters s ⁻¹' (a '' T)ᶜ) ∈ residual (ι → ℝ) := by
  apply residual_of_dense_open
  · exact (hk.image_of_continuousOn ha.continuousOn).isClosed.isOpen_compl.preimage
      (continuous_pi fun i ↦ continuous_apply _)
  apply dense_parameters
  apply dense_compl_of_dimH_lt_finrank
  refine (ha.dimH_image_le.trans (dimH_mono (subset_univ T))).trans_lt ?_
  rw [Real.dimH_univ_eq_finrank]
  simp only [Chart,finrank_pi,Fintype.card_fin,Fintype.card_coe]
  exact_mod_cast hs

end ANNS.GreeneWu
