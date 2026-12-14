module

public import ANNS.ChapterI.CellCylinder

/-! # Retractions and contractions on the two parts of a mapping cylinder
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Cylinder

variable {A X D Y G : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] [Group G] {f : C(A,X)} {g : C(A,D)}

open Space

variable [Nonempty A]

def foot : Space f g → X
  | base x => x
  | tip _ => f (Classical.arbitrary A)
  | band a _ _ _ => f a

def vertex : Space f g → D
  | base _ => g (Classical.arbitrary A)
  | tip d => d
  | band a _ _ _ => g a

def label : Space f g → A
  | base _ => Classical.arbitrary A
  | tip _ => Classical.arbitrary A
  | band a _ _ _ => a

theorem foot_ray (a : A) {t : I} (h : t ≠ 1) : foot (ray f g a t) = f a := by
  unfold ray;split_ifs <;> simp_all [foot]

theorem vertex_ray (a : A) {t : I} (h : t ≠ 0) : vertex (ray f g a t) = g a := by
  unfold ray;split_ifs <;> simp_all [vertex]

theorem overlaps {z : Space f g} (hl : z ∈ L f g) (hr : z ∈ R f g) :
    foot z = f (label z) ∧ vertex z = g (label z) := by
  cases z with
  | base _ => exact (hr rfl).elim
  | tip _ => exact (hl rfl).elim
  | band => exact ⟨rfl,rfl⟩

theorem foot_cont : ContinuousOn foot (L f g) := by
  apply desc openL
  · exact continuous_id.continuousOn
  · exact continuousOn_const
  · apply (f.continuous.comp continuous_fst).continuousOn.congr
    intro p hp
    exact foot_ray p.1 ((rayL _ _).mp hp)

theorem vertex_cont : ContinuousOn vertex (R f g) := by
  apply desc openR
  · exact continuousOn_const
  · exact continuous_id.continuousOn
  · apply (g.continuous.comp continuous_fst).continuousOn.congr
    intro p hp
    exact vertex_ray p.1 ((rayR _ _).mp hp)

theorem label_cont : ContinuousOn label (L f g ∩ R f g) := by
  apply desc (openL.inter openR) continuousOn_const continuousOn_const
  apply continuous_fst.continuousOn.congr
  rintro ⟨a,t⟩ ⟨h,k⟩
  change label (ray f g a t) = a
  rw [ray_band a t ((rayR _ _).mp k) ((rayL _ _).mp h)]
  rfl

def fromBase : Space f g → C(I,Space f g)
  | base x => ContinuousMap.const _ (base x)
  | tip d => ContinuousMap.const _ (tip d)
  | band a t _ _ => ⟨seg (ray f g a) 0 t,continuous_seg (continuous_ray a) _ _⟩

def toTip : Space f g → C(I,Space f g)
  | base x => ContinuousMap.const _ (base x)
  | tip d => ContinuousMap.const _ (tip d)
  | band a t _ _ => ⟨seg (ray f g a) t 1,continuous_seg (continuous_ray a) _ _⟩

omit [Nonempty A] in
theorem fromBase_ray (a : A) {t : I} (h : t ≠ 1) :
    ⇑(fromBase (ray f g a t)) = seg (ray f g a) 0 t := by
  by_cases ht : t = 0
  · subst t; simp [fromBase]; rfl
  rw [ray_band _ _ ht h];rfl

omit [Nonempty A] in
theorem toTip_ray (a : A) {t : I} (h : t ≠ 0) :
    ⇑(toTip (ray f g a t)) = seg (ray f g a) t 1 := by
  by_cases ht : t = 1
  · subst t; simp [toTip]; rfl
  rw [ray_band _ _ h ht];rfl

omit [Nonempty A] in
theorem fromBase_cont : ContinuousOn fromBase (L f g) := by
  apply desc openL
  · apply Continuous.continuousOn
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_base.comp continuous_fst
  · apply Continuous.continuousOn
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_tip.comp continuous_fst
  · let K : A × I → C(I,Space f g) := fun p ↦
      ⟨seg (ray f g p.1) 0 p.2,continuous_seg (continuous_ray _) _ _⟩
    have hk : Continuous K := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_bar.comp (show Continuous (fun z : (A × I) × I ↦
        (z.1.1,Icc.convexComb 0 z.1.2 z.2)) by unfold Icc.convexComb; fun_prop)
    exact hk.continuousOn.congr fun p hp ↦ DFunLike.coe_injective
      (fromBase_ray _ ((rayL _ _).mp hp))

omit [Nonempty A] in
theorem toTip_cont : ContinuousOn toTip (R f g) := by
  apply desc openR
  · apply Continuous.continuousOn
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_base.comp continuous_fst
  · apply Continuous.continuousOn
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_tip.comp continuous_fst
  · let K : A × I → C(I,Space f g) := fun p ↦
      ⟨seg (ray f g p.1) p.2 1,continuous_seg (continuous_ray _) _ _⟩
    have hk : Continuous K := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_bar.comp (show Continuous (fun z : (A × I) × I ↦
        (z.1.1,Icc.convexComb z.1.2 1 z.2)) by unfold Icc.convexComb; fun_prop)
    exact hk.continuousOn.congr fun p hp ↦ DFunLike.coe_injective
      (toTip_ray _ ((rayR _ _).mp hp))

theorem fromBase_ends {z : Space f g} (h : z ∈ L f g) :
    fromBase z 0 = base (foot z) ∧ fromBase z 1 = z := by
  cases z with
  | base _ => exact ⟨rfl,rfl⟩
  | tip _ => exact (h rfl).elim
  | band a t ht k =>
    rw [← ray_band a t ht k,foot_ray a k,fromBase_ray a k,seg_zero,seg_one,ray_zero]
    exact ⟨rfl,rfl⟩

theorem toTip_ends {z : Space f g} (h : z ∈ R f g) :
    toTip z 0 = z ∧ toTip z 1 = tip (vertex z) := by
  cases z with
  | base _ => exact (h rfl).elim
  | tip _ => exact ⟨rfl,rfl⟩
  | band a t ht k =>
    rw [← ray_band a t ht k,vertex_ray a ht,toTip_ray a ht,seg_zero,seg_one,ray_one]
    exact ⟨rfl,rfl⟩


end Cylinder

end ANNS.AlgebraicTopology.Cell
