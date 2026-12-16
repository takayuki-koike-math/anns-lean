module

public import ANNS.ChapterII.FlatExtensionTransport

/-! # II.3.117. A locally constant change of coordinates along a homotopy -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
open Topology Filter unitInterval

namespace Transport

variable {Y : TopCat.{0}} {ι G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (c : Cocycle ι X G) {f g : C(Y,X)} (H : ContinuousMap.Homotopy f g)

def W (c : Cocycle ι X G) (f g : C(Y,X)) (i : ι × ι) :=
  (f ⁻¹' c.U i.1) ∩ (g ⁻¹' c.U i.2)

variable (i : ι × ι)

def start : C(↥(W c f g i),Space c) :=
  ⟨fun x ↦ c.chartLift i.1 (⟨f x.val,x.property.1⟩,1),
    (c.continuous_chartLift _).comp
      (((f.continuous.comp continuous_subtypeVal).subtype_mk _).prodMk continuous_const)⟩

def track : C(I × ↥(W c f g i),X) :=
  ⟨fun p ↦ H (p.1,p.2.val), H.continuous.comp (continuous_id.prodMap continuous_subtypeVal)⟩

theorem start_eq (x : W c f g i) : track c H i (0,x) = base c (start c i x) :=
  H.apply_zero x.val

def lift : C(I × ↥(W c f g i),Space c) :=
  c.isCoveringMap_projection.liftHomotopy (track c H i) (start c i) (start_eq c H i)

theorem lift_zero (x : W c f g i) :
    lift c H i (0,x) = c.chartLift i.1 (⟨f x.val,x.property.1⟩,1) :=
  c.isCoveringMap_projection.liftHomotopy_zero (track c H i) (start c i) (start_eq c H i) x

theorem lift_base (x : W c f g i) (t : I) : base c (lift c H i (t,x)) = H (t,x.val) :=
  congrFun (c.isCoveringMap_projection.liftHomotopy_lifts
    (track c H i) (start c i) (start_eq c H i)) (t,x)

theorem lift_end (x : W c f g i) : base c (lift c H i (1,x)) = g x.val :=
  (lift_base c H i x 1).trans (H.apply_one x.val)

def factor (x : W c f g i) := coord c i.2 (lift c H i (1,x))

theorem factor_local : IsLocallyConstant (factor c H i) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  let L : W c f g i → Space c := fun z ↦ lift c H i (1,z)
  have h : base c (L x) ∈ c.U i.2 := by unfold L; rw [lift_end]; exact x.property.2
  have hl : Continuous L :=
    (lift c H i).continuous.comp (continuous_const.prodMk continuous_id)
  exact (coord_cont c _ _ h).comp hl.continuousAt

theorem coord_initial (x : W c f g i) (j : ι) (hj : f x.val ∈ c.U j) :
    coord c j (lift c H i (0,x)) = c.transition j i.1 (f x.val) := by
  rw [lift_zero]
  unfold coord
  rw [c.chartLift_transition j i.1 hj x.property.1]
  exact mul_one _

theorem factor_compatible (j : ι × ι) (x : Y) (hi : x ∈ W c f g i) (hj : x ∈ W c f g j) :
    factor c H i ⟨x,hi⟩ * c.transition i.1 j.1 (f x) =
      c.transition i.2 j.2 (g x) * factor c H j ⟨x,hj⟩ := by
  let a : C(I,Space c) := ⟨fun t ↦ lift c H i (t,⟨x,hi⟩),
    (lift c H i).continuous.comp (continuous_id.prodMk continuous_const)⟩
  let b : C(I,Space c) := ⟨fun t ↦ lift c H j (t,⟨x,hj⟩),
    (lift c H j).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he (t : I) : base c (a t) = base c (b t) :=
    (lift_base c H i ⟨x,hi⟩ t).trans (lift_base c H j ⟨x,hj⟩ t).symm
  have h₀ : base c (a 0) ∈ c.U i.1 := hi.1 |> fun h ↦
    (show base c (a 0) = f x from (lift_base c H i ⟨x,hi⟩ 0).trans (H.apply_zero x)).symm ▸ h
  have h₁ : base c (a 1) ∈ c.U i.2 := by
    have h : base c (a 1) = g x := lift_end c H i ⟨x,hi⟩
    rw [h]
    exact hi.2
  have e := ratio_constant c a b he
  rw [ratio_eq c _ _ (he 0) i.1 h₀,ratio_eq c _ _ (he 1) i.2 h₁] at e
  have ha : coord c i.1 (a 0) = 1 :=
    (coord_initial c H i ⟨x,hi⟩ i.1 hi.1).trans (c.transition_self _ hi.1)
  have hb : coord c i.1 (b 0) = c.transition i.1 j.1 (f x) :=
    coord_initial c H j ⟨x,hj⟩ i.1 hi.1
  have h : base c (b 1) = g x := lift_end c H j ⟨x,hj⟩
  have h' : coord c i.2 (b 1) = c.transition i.2 j.2 (base c (b 1)) * coord c j.2 (b 1) :=
    c.coordinate_change _ _ _ (show base c (b 1) ∈ c.U i.2 by rw [← he 1]; exact h₁)
      (show base c (b 1) ∈ c.U j.2 by rw [h]; exact hj.2)
  rw [ha,hb,inv_one,one_mul,h',h] at e
  exact eq_inv_mul_iff_mul_eq.mp e

end Transport

end Extension
end FlatClass
end ANNS.ChapterII.Transition
