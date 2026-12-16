module

public import ANNS.ChapterII.TransitionTriangulated

/-! # Mini-Exercise II.3.88. Lifting arbitrary flat transition data after refinement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open Function Set Bundle Topology
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars

variable {X : Type} [TopologicalSpace X]
variable {ι : Type} [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]

theorem log_data (b : X) (h : SimpleNeighborhoods X) (c : Cocycle ι X ℂˣ) (hc : c.IsFlat) :
    ∃ (V : X → Set X) (r : X → ι) (l : X → X → X → ℂ), (∀ i, IsOpen (V i)) ∧
      (∀ x, ∃ i, x ∈ V i) ∧ (∀ i, V i ⊆ c.U (r i)) ∧
      (∀ i j, IsLocallyConstant (fun x : ↥(V i ∩ V j) ↦ l i j x)) ∧
      (∀ i j k x, l i j x + l j k x = l i k x) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → Exp (l i j x) = c.transition (r i) (r j) x) := by
  let T := localPaths b h
  obtain ⟨i,hi⟩ := c.cover b
  obtain ⟨j,hj⟩ := T.cover b
  let ρ := c.flatMonodromy (F := ℂˣ) hc i hi
  obtain ⟨σ,hσ⟩ := lift_monodromy ρ
  have he : Conjugate ρ ((T.suspension ρ).flatMonodromy (F := ℂˣ) (T.flat ρ) j hj) :=
    (conjugate_iff_eq b ℂˣ _ _).mpr (T.realize ρ ℂˣ j hj).symm
  obtain ⟨D,hD,hf⟩ := gauge_of_conjugate c (T.suspension ρ) hc (T.flat ρ) i j hi hj he
  let w (i j x : X) := (σ (frameChange (T.s (D.r i) x) (T.s (D.r j) x))).toAdd
  choose z hz using exp_surjective
  let t (i x : X) := z (D.ψ i x)
  refine ⟨D.W,D.l,fun i j x ↦ w i j x + t j x - t i x,D.opened,D.cover,D.left,?_,?_,?_⟩
  · intro u v
    let W := D.W u ∩ D.W v
    have hw : IsLocallyConstant (fun x : W ↦ w u v x) :=
      ((T.factors_local σ (D.r u) (D.r v)).comp Multiplicative.toAdd).comp_continuous
        (show Continuous (fun x : W ↦ (⟨x.val,D.right u x.property.1,D.right v x.property.2⟩ :
          ↥(T.U (D.r u) ∩ T.U (D.r v)))) from continuous_subtypeVal.subtype_mk _)
    have ht (i : X) (hi : W ⊆ D.W i) : IsLocallyConstant (fun x : W ↦ t i x) :=
      ((hf i).comp z).comp_continuous (show Continuous (fun x : W ↦ (⟨x.val,hi x.property⟩ :
        D.W i)) from continuous_subtypeVal.subtype_mk _)
    exact (hw.add (ht v inter_subset_right)).sub (ht u inter_subset_left)
  · intro u v k x
    have hw : w u v x + w v k x = w u k x :=
      congrArg Multiplicative.toAdd ((σ.map_mul _ _).symm.trans (congrArg σ (frame_mul _ _ _)))
    dsimp only
    rw [← hw]
    abel
  · intro u v x hu hv
    have he : D.ψ u x * c.transition (D.l u) (D.l v) x * (D.ψ v x)⁻¹ =
        ρ (frameChange (T.s (D.r u) x) (T.s (D.r v) x)) := hD u v x hu hv
    unfold w t
    rw [exp_sub,exp_add,hσ,hz,hz,← he]
    rw [inv_mul_cancel_right,mul_div_cancel_left]

end ANNS.ChapterII.Transition
