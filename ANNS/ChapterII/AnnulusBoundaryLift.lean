module

public import ANNS.ChapterII.CoordinateCrossings
public import ANNS.ChapterI.CellCircle
public import Mathlib.Topology.Algebra.Group.Units

/-! # Exercise II.2(i). The obstruction on the full annulus

Descend a closed lift to the circle using I.7 and lift the radial homotopy.
The endpoints are taken in the positive order of the Appendix, pp. 883–884.
-/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

def wind (f : C(domain, ℂˣ)) : ℤ :=
  winding (loopClass (basedPhase (around f) (around_closed f)))

theorem wind_coordinate : wind coordinateUnit = 1 := by
  rw [wind,coordinate_phase,generator_winding]

theorem wind_mul (f g : C(domain, ℂˣ)) : wind (f * g) = wind f + wind g := by
  obtain ⟨a,ha⟩ := path_log (around f)
  obtain ⟨b,hb⟩ := path_log (around g)
  have h (t : I) : Exp ((a+b) t) = around (f*g) t := by
    rw [ContinuousMap.add_apply,exp_add,ha,hb]
    rfl
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add,wind,wind,wind,← winding_lift _ _ _ h,
    ← winding_lift _ _ _ ha,← winding_lift _ _ _ hb]
  simp only [ContinuousMap.add_apply]
  abel

theorem wind_exp (f : C(domain, ℂˣ)) (g : C(domain,ℂ)) (hg : ∀ x, Exp (g x) = f x) :
    wind f = 0 := by
  let G : C(I,ℂ) := ⟨g ∘ traverse,g.continuous.comp traverse_continuous⟩
  have he (t : I) : Exp (G t) = around f t := hg (traverse t)
  apply Int.cast_injective (α := ℂ)
  rw [wind,← winding_lift _ _ _ he,Int.cast_zero]
  exact sub_eq_zero.mpr (congrArg g traverse_closed)

def includeCircle (z : Circle) : domain :=
  ⟨(z : ℂ),by change 1/2 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 2; rw [Circle.norm_coe]; norm_num⟩

theorem circle_log (f : C(domain, ℂˣ)) (h : wind f = 0) :
    ∃ L : C(Circle,ℂ), ∀ z, Exp (L z) = f (includeCircle z) := by
  obtain ⟨g,hg⟩ := path_log (around f)
  have e : g 1 = g 0 := sub_eq_zero.mp
    ((winding_lift _ (around_closed f) g hg).trans (by rw [← wind,h,Int.cast_zero]))
  let p : Path (g 0) (g 0) := ⟨g,rfl,e⟩
  refine ⟨Cell.attaching p,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := Cell.once_quotient.surjective z
  rw [show Cell.attaching p (Cell.once t) = g t from congrFun (Cell.attaching_once p) t,hg,
    Cell.once_apply]
  rfl

def radial : C(I × domain,domain) where
  toFun y := ⟨(phase (coordinateUnit y.2) : ℂ) *
    (((1 - y.1.val + y.1.val * ‖y.2.val‖ : ℝ)) : ℂ),by
      let a := 1 - y.1.val + y.1.val * ‖y.2.val‖
      have hl : 1/2 < a := by
        dsimp [a]
        rcases y.1.property.1.eq_or_lt with e | e
        · rw [← e]; norm_num
        · linarith [y.1.property.2,mul_lt_mul_of_pos_left y.2.property.1 e]
      have hu : a < 2 := by
        dsimp [a]
        rcases y.1.property.1.eq_or_lt with e | e
        · rw [← e]; norm_num
        · linarith [y.1.property.2,mul_lt_mul_of_pos_left y.2.property.2 e]
      change 1/2 < ‖(phase (coordinateUnit y.2) : ℂ) * (a : ℂ)‖ ∧
        ‖(phase (coordinateUnit y.2) : ℂ) * (a : ℂ)‖ < 2
      rw [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a)]
      exact ⟨hl,hu⟩⟩
  continuous_toFun := by
    have hp := phase_continuous.comp (coordinateUnit.continuous.comp
      (continuous_snd : Continuous (Prod.snd : I × domain → domain)))
    exact (Continuous.mul (continuous_subtypeVal.comp hp) (by fun_prop)).subtype_mk _

theorem radial_zero (x : domain) : radial (0,x) = includeCircle (phase (coordinateUnit x)) := by
  apply Subtype.ext
  change (phase (coordinateUnit x) : ℂ) * ((1 - (0 : I).val + (0 : I).val * ‖x.val‖ : ℝ) : ℂ) = _
  simp [includeCircle]

theorem radial_one (x : domain) : radial (1,x) = x := by
  apply Subtype.ext
  change x.val / (‖x.val‖ : ℂ) * ((1 - (1 : I).val + (1 : I).val * ‖x.val‖ : ℝ) : ℂ) = x.val
  simp only [show (1 : I).val = 1 from rfl,sub_self,one_mul,zero_add]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero x)))

theorem log_of_wind_zero (f : C(domain, ℂˣ)) (h : wind f = 0) :
    ∃ g : C(domain,ℂ), ∀ x, Exp (g x) = f x := by
  obtain ⟨L,hL⟩ := circle_log f h
  let H (y : I × domain) := f (radial y) / f (radial (0,y.2))
  obtain ⟨G,hG,eG,_⟩ := log_lift H (by
    unfold H
    simp only [div_eq_mul_inv]
    exact (f.continuous.comp radial.continuous).mul
      ((f.continuous.comp radial.continuous).comp (continuous_const.prodMk continuous_snd)).inv) 0 (by intro x; simp [H])
  refine ⟨⟨fun x ↦ G (1,x) + L (phase (coordinateUnit x)),
    (hG.comp (continuous_const.prodMk continuous_id)).add
      (L.continuous.comp (phase_continuous.comp coordinateUnit.continuous))⟩,fun x ↦ ?_⟩
  change Exp (G (1,x) + L (phase (coordinateUnit x))) = _
  rw [exp_add,eG,hL,← radial_zero]
  exact (div_mul_cancel _ _).trans (congrArg f (radial_one x))

end ANNS.ChapterII.AnnularExponential
