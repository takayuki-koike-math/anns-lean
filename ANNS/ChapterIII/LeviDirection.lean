module

public import ANNS.ChapterIII.QConvexCharts
public import ANNS.ChapterIII.LeviGrowth
public import ANNS.ChapterIII.LeviQuadratic

/-! # ANNS III.2.154. A single positive Levi direction and scalar changes away from critical points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Direction

open ComplexTangent OneOne Hypersurface Jet Plurisubharmonic Plurisubharmonic.Chain
open Filter Set
open scoped ComplexOrder ComplexConjugate Topology ContDiff
variable {n : ℕ} {f : H n → ℝ} {x v : H n} {t r : ℝ} {χ : ℝ → ℝ}

/-- Contribution of the differential to the diagonal Levi form. -/
def radial (f : H n → ℝ) (x v : H n) :=
  ((fderiv ℝ f x v)^2 + (fderiv ℝ f x (Complex.I • v))^2) / 4

theorem radial_nonneg (f : H n → ℝ) (x v : H n) : 0 ≤ radial f x v := by
  unfold radial
  positivity

theorem radial_pos (e : fderiv ℝ f x v ≠ 0) : 0 < radial f x v :=
  div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)) (by norm_num)

theorem compose (d : ContDiffAt ℝ 2 f x) (c : ContDiffAt ℝ 2 χ (f x)) (v : H n) :
    quad (χ ∘ f) x v = deriv χ (f x) * quad f x v + deriv (deriv χ) (f x) * radial f x v := by
  rw [quad_real,quad_real,radial,sndD_comp c d,sndD_comp c d,first_scalar,first_scalar,
    second_scalar c,second_scalar c]
  ring

theorem radial_cont (d : ContDiffAt ℝ 2 f x) (v : H n) :
    ContinuousAt (fun y => radial f y v) x := by
  have e (w : H n) : ContinuousAt (fun y => fderiv ℝ f y w) x :=
    (d.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  exact (((e v).pow 2).add ((e (Complex.I • v)).pow 2)).div_const 4

theorem quad_cont (d : ContDiffAt ℝ 2 f x) (v : H n) :
    ContinuousAt (fun y => quad f y v) x := by
  have i : ContDiffAt ℝ 1 (fderiv ℝ f) x := d.fderiv_right (by norm_num)
  have e (w : H n) : ContinuousAt (fun y => sndD f y w w) x :=
    ((i.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).clm_apply continuousAt_const
  simp only [quad_real]
  exact ((e v).add (e (Complex.I • v))).div_const 4

theorem sufficient (d : ContDiffAt ℝ 2 f x) (b : 0 < quad f x v) :
    Test .strong n f x := by
  have i : v ≠ 0 := by
    intro e
    simp [e,quad_real,sndD] at b
  apply (Test.planes d).mpr
  refine ⟨Submodule.span ℂ {v},by rw [show n + 1 - n = 1 by omega,finrank_span_singleton i],?_⟩
  intro w hw p
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have l : c ≠ 0 := fun e => p (by rw [e,zero_smul])
  change 0 < h (Strict.matrix f x) (c • v) (c • v)
  rw [h_left,h_right,← mul_assoc,Complex.mul_conj,h_quad d,← Complex.ofReal_mul,
    Complex.zero_lt_real]
  exact mul_pos (Complex.normSq_pos.mpr l) b

def Improved (f : H n → ℝ) (t : ℝ) (x : H n) : Prop :=
  ∃ v, 0 < quad f x v + t * radial f x v

theorem Improved.mono (k : Improved f t x) (i : t ≤ r) : Improved f r x := by
  obtain ⟨v,h⟩ := k
  exact ⟨v,h.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right i (radial_nonneg _ _ _)) _)⟩

theorem Improved.near (k : Improved f t x) (d : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, Improved f t y := by
  obtain ⟨v,h⟩ := k
  have i := (quad_cont d v).add ((continuousAt_const (y := t)).mul (radial_cont d v))
  exact (i.eventually (lt_mem_nhds h)).mono fun _ j => ⟨v,j⟩

theorem improve (h : fderiv ℝ f x = 0 → ∃ v, 0 < quad f x v) :
    ∃ t, Improved f t x := by
  by_cases e : fderiv ℝ f x = 0
  · obtain ⟨v,r⟩ := h e
    exact ⟨0,v,by simpa using r⟩
  obtain ⟨v,b⟩ : ∃ v, fderiv ℝ f x v ≠ 0 := by
    by_contra! j
    exact e (ContinuousLinearMap.ext j)
  refine ⟨(1 - quad f x v) / radial f x v,v,?_⟩
  rw [div_mul_cancel₀ _ (radial_pos b).ne']
  linarith

theorem Improved.post (h : Improved f t x) (d : ContDiffAt ℝ 2 f x)
    (c : ContDiffAt ℝ 2 χ (f x)) (p : 0 < deriv χ (f x))
    (e : deriv χ (f x) * t ≤ deriv (deriv χ) (f x)) :
    Test .strong n (χ ∘ f) x := by
  obtain ⟨v,j⟩ := h
  apply sufficient (v := v) (c.comp x d)
  rw [compose d c]
  have m := mul_pos p j
  rw [mul_add,← mul_assoc] at m
  exact m.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right e (radial_nonneg _ _ _)) _)

end ANNS.ChapterIII.QConvexity.Direction

