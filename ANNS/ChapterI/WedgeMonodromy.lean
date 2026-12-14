module

public import ANNS.ChapterI.TwoCircleWedge
public import ANNS.ChapterI.HeisenbergCover

/-! # Two circle generators detected by the integral Heisenberg group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.AlgebraicTopology.TwoCircles

open Heisenberg unitInterval

def normalize : C(ℝ,Circle) := ⟨circleCover,circleCover_covering.continuous⟩

theorem quotient_circle : IsQuotientMap normalize := circleCover_quotient.toIsQuotientMap

def axis (b : Bool) : C(ℝ,Space) := if b then
    ⟨fun t ↦ (t,0,0),by fun_prop⟩ else ⟨fun t ↦ (0,t,0),by fun_prop⟩

def spin (b : Bool) (n : ℤ) : lattice := if b then translate n 0 0 else translate 0 n 0

theorem shifted_axis (b : Bool) (n : ℤ) (t : ℝ) :
    spin b n • axis b t = axis b (n+t) := by
  change (spin b n).val (axis b t) = _
  cases b <;> simp [axis,spin,translate,shift,add_comm]

def travel (b : Bool) : C(ℝ,Base) := ⟨cover ∘ axis b, covering.continuous.comp (axis b).continuous⟩

theorem periodic (b : Bool) : FactorsThrough (travel b) normalize := by
  intro s t h
  obtain ⟨⟨a,n,ha⟩,he⟩ := circleCover_quotient.apply_eq_iff_mem_orbit.mp h
  change a + t = s at he
  change n • (1:ℝ) = a at ha
  rw [← he,← ha,zsmul_eq_mul,mul_one]
  exact covering.apply_eq_iff_mem_orbit.mpr ⟨spin b n, shifted_axis b n t⟩

def send (b : Bool) : C(Circle,Base) := quotient_circle.lift (travel b) (periodic b)

theorem send_apply (b : Bool) (t : ℝ) :
    send b (circleCover t) = cover (axis b t) :=
  DFunLike.congr_fun (quotient_circle.lift_comp (travel b) (periodic b)) t

theorem send_one (b : Bool) : send b 1 = point := by
  rw [← circleCover_zero,send_apply]
  cases b <;> rfl

def compare : C(Wedge,Base) :=
  glue (send true) (send false) ((send_one _).trans (send_one _).symm)


theorem detected {x : Base} (hx : x = point) (p q : Path x x)
    (hp : ∀ t : I, p t = cover (axis true t)) (hq : ∀ t : I, q t = cover (axis false t)) :
    loopClass p * loopClass q ≠ loopClass q * loopClass p := by
  subst x
  have detect (b : Bool) (γ : Path point point)
      (h : ∀ t : I, γ t = cover (axis b t)) : groupEquiv (loopClass γ) = spin b 1 := by
    let f : C(I,Space) := ⟨fun t ↦ axis b t, (axis b).continuous.comp continuous_subtypeVal⟩
    apply lifted_class γ f _ (funext fun t ↦ (h t).symm)
    · cases b <;> rfl
    · have h0 : axis b 0 = 0 := by cases b <;> rfl
      rw [← h0, shifted_axis]
      simp [f]
  intro he
  have ht := congrArg groupEquiv he
  rw [map_mul,map_mul,detect true p hp,detect false q hq] at ht
  exact noncommuting ht

/-- The two based loops of the wedge do not commute. This argument uses a
single test covering and does not require the Seifert–van Kampen theorem. -/
theorem generators :
    loopClass first * loopClass second ≠ loopClass second * loopClass first := by
  intro h
  have he := congrArg (induced compare origin) h
  rw [map_mul,map_mul,induced_loopClass,induced_loopClass] at he
  exact detected (x := compare origin) (send_one true)
    (first.map compare.continuous) (second.map compare.continuous)
    (fun t ↦ send_apply true t) (fun t ↦ send_apply false t) he

/-- ANNS Mini-Exercise I.7.1(iv), on the space of Appendix p. 838. -/
theorem mini_7_1_iv :
    LocallyPathConnectedSpace Wedge ∧ PathConnectedSpace Wedge ∧
      ∃ a b : Pi1 Wedge origin, a * b ≠ b * a :=
  ⟨wedge_local,wedge_path,_,_,generators⟩

end ANNS.AlgebraicTopology.TwoCircles
