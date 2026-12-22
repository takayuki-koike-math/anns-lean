module

public import ANNS.ChapterIII.GrauertLeaves
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.190. The strips and the complement of the middle three-torus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

def band (a b : ℝ) : Opens T :=
  ⟨{x | x 0 ∈ ((↑) : ℝ → Circle) '' Ioo a b},
    ((AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph.isOpenMap _ isOpen_Ioo).preimage (continuous_apply 0)⟩

def height (a : ℝ) (x : T) : ℝ := AddCircle.equivIco (1:ℝ) a (x 0)

theorem coe_height (a : ℝ) (x : T) : (height a x : Circle) = x 0 :=
  AddCircle.coe_equivIco

theorem at_height (j : b ≤ a+1) {x : T} (h : x ∈ band a b) :
    height a x ∈ Ioo a b := by
  obtain ⟨u,h,k⟩ := h
  have t : u ∈ Ico a (a+1) := ⟨h.1.le,h.2.trans_le j⟩
  unfold height
  rw [← k,AddCircle.equivIco_coe_eq t]
  exact h

theorem at_level {x : T} (j : b ≤ a+1) (i : c ∈ Ioo a b) (h : x ∈ level c) :
    height a x = c := by
  change x 0 = (c : Circle) at h
  have hc : c ∈ Ico a (a+1) := ⟨i.1.le,i.2.trans_le j⟩
  unfold height
  rw [h,AddCircle.equivIco_coe_eq hc]

theorem level_in_band (i : c ∈ Ioo a b) : level c ⊆ band a b := fun _ h =>
  ⟨c,i,Eq.symm h⟩

theorem punctured : (band 0 1 : Set T) = (level 0)ᶜ := by
  ext x
  change x ∈ band 0 1 ↔ x 0 ≠ ((0:ℝ) : Circle)
  constructor
  · intro h m
    have e : height 0 x = 0 := by
      unfold height
      rw [m,AddCircle.equivIco_coe_eq (show (0:ℝ) ∈ Ico 0 (0+1) by simp)]
    exact (ne_of_gt (at_height (by norm_num) h).1) e
  intro hx
  have b : height 0 x ∈ Ico 0 (0+1) := (AddCircle.equivIco (1:ℝ) 0 (x 0)).property
  refine ⟨height 0 x,⟨b.1.lt_of_ne ?_,by simpa using b.2⟩,coe_height _ _⟩
  intro k
  exact hx ((coe_height _ _).symm.trans (congrArg ((↑) : ℝ → Circle) k.symm))

theorem lift_level (θ : ℝ) {x : T} (h : x ∈ level c) :
    ∃ z : H 2, (z 0).re = c ∧ πθ θ z = x := by
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (x 1)
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (x 2)
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (x 3)
  refine ⟨pair ⟨c,y + θ*u⟩ ⟨u,v⟩,rfl,?_⟩
  ext i
  fin_cases i
  · exact Eq.symm h
  · change (((y + θ*u - θ*u : ℝ)) : Circle) = x 1
    rw [add_sub_cancel_right]
    exact hy
  · exact hu
  · exact hv

def strip (a b : ℝ) : Set (H 2) := {z | (z 0).re ∈ Ioo a b}

theorem range_strip (θ a b : ℝ) : πθ θ '' strip a b = (band a b : Set T) := by
  apply Subset.antisymm
  · rintro _ ⟨z,h,rfl⟩
    exact ⟨(z 0).re,h,rfl⟩
  rintro x ⟨c,h,k⟩
  obtain ⟨z,e,rfl⟩ := lift_level θ (x:=x) (c:=c) k.symm
  exact ⟨z,show (z 0).re ∈ Ioo a b by rwa [e],rfl⟩

theorem connected (a b : ℝ) : IsPreconnected (band a b : Set T) := by
  let L : H 2 →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj 0)
  have h : Convex ℝ (strip a b) := (convex_Ioo a b).linear_preimage L.toLinearMap
  rw [← range_strip 0 a b]
  exact h.isPreconnected.image _ (cover 0).local_homeomorph.continuous.continuousOn

end ANNS.ChapterIII.GrauertTorus

