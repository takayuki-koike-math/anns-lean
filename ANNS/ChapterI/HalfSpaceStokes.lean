module

public import ANNS.ChapterI.CompactFormStokes

/-! # Stokes on a coordinate half-space in every positive dimension

The outward orientation on the boundary x_i = 0 of x_i ≥ 0 gives the negative
of the i-th alternating face coefficient. Compact support reduces the theorem
to a finite box; the other faces vanish. This is the boundary-chart local
theorem, not yet the partition-of-unity theorem for an arbitrary boundary atlas.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.BoxFormStokes

variable {n : ℕ}

def halfSpace (i : Fin (n+1)) : Set (Model n) := {x | 0 ≤ x i}

theorem measurableSet_halfSpace (i : Fin (n+1)) : MeasurableSet (halfSpace i) :=
  measurableSet_le measurable_const (measurable_pi_apply i)

theorem halfSpace_stokes (i : Fin (n+1)) (η : Model n → Form n)
    (hη : ContDiff ℝ ∞ η) (hK : HasCompactSupport η) :
    (∫ x in halfSpace i,extDeriv η x (frame n))=
      -(∫ y : Fin n → ℝ,faceCoefficient n i (η (i.insertNth 0 y))) := by
  classical
  obtain ⟨r,hr,hbound⟩ := exists_support_coordinate_bound η hK
  let a : Model n := update (fun _ ↦ -r) i 0
  let b : Model n := fun _ ↦ r
  have hai : a i=0 := by simp [a]
  have haj (j : Fin (n+1)) (hj : j ≠ i) : a j= -r := by simp [a,hj]
  have hab : a ≤ b := by
    intro j
    by_cases hj : j=i
    · subst j; simpa [b,hai] using hr.le
    · rw [haj j hj]; exact neg_le_self hr.le
  have hsub : Icc a b ⊆ halfSpace i := fun x hx ↦ by
    change 0 ≤ x i
    simpa only [hai] using hx.1 i
  have hI : (∫ x in halfSpace i,extDeriv η x (frame n))=
      ∫ x in Icc a b,extDeriv η x (frame n) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_halfSpace i) hsub
    intro x hx
    have hz : extDeriv η x=0 := by
      by_contra hn
      have hs := ExteriorDerivative.tsupport_extDeriv_subset (Model n) ℂ n η
        (subset_tsupport (extDeriv η) hn)
      apply hx.2
      refine ⟨fun j ↦ ?_,fun j ↦ (abs_lt.mp (hbound x hs j)).2.le⟩
      by_cases hj : j=i
      · subst j; simpa only [hai,halfSpace,mem_ofPred_eq] using hx.1
      · rw [haj j hj]; exact (abs_lt.mp (hbound x hs j)).1.le
    rw [hz]; rfl
  have hu (j : Fin (n+1)) (y : Fin n → ℝ) : η (j.insertNth (b j) y)=0 :=
    form_zero_of_coordinate_bound η hbound j (by simp [b,abs_of_pos hr])
  have hl (j : Fin (n+1)) (hj : j ≠ i) (y : Fin n → ℝ) : η (j.insertNth (a j) y)=0 :=
    form_zero_of_coordinate_bound η hbound j (by simp [haj j hj,abs_of_pos hr])
  have hB : boundaryIntegral n η a b=
      -(∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),faceCoefficient n i (η (i.insertNth 0 y))) := by
    unfold boundaryIntegral
    rw [Finset.sum_eq_single i]
    · simp only [hu,map_zero,integral_zero,zero_sub,hai]
    · intro j _ hji
      simp only [hu,hl j hji,map_zero,integral_zero,sub_self]
    · simp
  have hface : (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      faceCoefficient n i (η (i.insertNth 0 y)))=
        ∫ y : Fin n → ℝ,faceCoefficient n i (η (i.insertNth 0 y)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : η (i.insertNth 0 y)=0 := by
      by_contra hn
      have hs := subset_tsupport η hn
      apply hy
      constructor
      · intro j
        have H := (abs_lt.mp (hbound _ hs (i.succAbove j))).1.le
        simpa only [comp_apply,haj _ (Fin.succAbove_ne _ _),Fin.insertNth_apply_succAbove] using H
      · intro j
        have H := (abs_lt.mp (hbound _ hs (i.succAbove j))).2.le
        simpa only [comp_apply,b,Fin.insertNth_apply_succAbove] using H
    rw [hz,map_zero]
  rw [hI,stokes_global n η hη a b hab,hB,hface]

theorem halfSpace_stokes_on (i : Fin (n+1)) (η : Model n → Form n)
    {U : Set (Model n)} (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U)
    (hK : HasCompactSupport η) (hsub : tsupport η ⊆ U) :
    (∫ x in halfSpace i,extDeriv η x (frame n))=
      -(∫ y : Fin n → ℝ,faceCoefficient n i (η (i.insertNth 0 y))) :=
  halfSpace_stokes i η (contDiff_of_support_subset η hU hη hsub) hK

end ANNS.BoxFormStokes
