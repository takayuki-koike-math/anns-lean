module

public import ANNS.ChapterI.TorusMorseIndex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # I.8.11. Revolving two circles and the relative topology of the image -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open Real

abbrev Space := ℝ × ℝ × ℝ
def surface (p : ℝ × ℝ) := param p.1 p.2
def torus := range surface

def radial (x : Space) : ℝ := √(x.1 ^ 2 + x.2.1 ^ 2)

theorem radius_pos (v : ℝ) : 0 < 2 + cos v := by
  linarith [neg_one_le_cos v]

theorem radius_sq (p : ℝ × ℝ) :
    (surface p).1 ^ 2 + (surface p).2.1 ^ 2 = (2 + cos p.2) ^ 2 := by
  simp only [surface, param]
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem radial_surface (p : ℝ × ℝ) : radial (surface p) = 2 + cos p.2 := by
  rw [radial, radius_sq, sqrt_sq (radius_pos _).le]

theorem smooth_surface : ContDiff ℝ ∞ surface := by
  unfold surface param
  fun_prop

def revolve (z : Circle × Circle) : Space :=
  ((2 + (z.2 : ℂ).re) * (z.1 : ℂ).re, (2 + (z.2 : ℂ).re) * (z.1 : ℂ).im, (z.2 : ℂ).im)

theorem revolve_exp (u v : ℝ) : revolve (Circle.exp u, Circle.exp v) = surface (u,v) := by
  simp [revolve, surface, param, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem revolve_injective : Injective revolve := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨u,rfl⟩ := Circle.exp_surjective a
  obtain ⟨v,rfl⟩ := Circle.exp_surjective b
  obtain ⟨s,rfl⟩ := Circle.exp_surjective c
  obtain ⟨t,rfl⟩ := Circle.exp_surjective d
  rw [revolve_exp, revolve_exp] at h
  have he := congrArg radial h
  rw [radial_surface, radial_surface] at he
  change 2 + cos v = 2 + cos t at he
  simp only [surface, param, Prod.mk.injEq] at h
  rw [← he] at h
  have h' := mul_left_cancel₀ (radius_pos v).ne' h.1
  have h'' := mul_left_cancel₀ (radius_pos v).ne' h.2.1
  apply Prod.ext <;> apply Subtype.ext <;> apply Complex.ext <;>
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · exact h'
  · exact h''
  · exact add_left_cancel he
  · exact h.2.2

theorem revolve_closed : IsClosedEmbedding revolve := by
  have h : Continuous revolve := by unfold revolve; fun_prop
  exact h.isClosedEmbedding revolve_injective

theorem revolve_range : range revolve = torus := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨u,rfl⟩ := Circle.exp_surjective a
    obtain ⟨v,rfl⟩ := Circle.exp_surjective b
    exact ⟨(u,v),(revolve_exp u v).symm⟩
  · rintro ⟨⟨u,v⟩,rfl⟩
    exact ⟨(Circle.exp u,Circle.exp v),revolve_exp u v⟩

def torusHomeomorph : Circle × Circle ≃ₜ torus :=
  revolve_closed.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr revolve_range)

theorem surface_nhds (p : ℝ × ℝ) :
    Filter.map surface (𝓝 p) = 𝓝[torus] (surface p) := by
  let e := Prod.map Circle.exp Circle.exp
  have ho : IsOpenMap e :=
    isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap
  have hc : Continuous e := Circle.exp.continuous.prodMap Circle.exp.continuous
  have he : surface = revolve ∘ e := funext fun q ↦ (revolve_exp q.1 q.2).symm
  rw [he, ← Filter.map_map, ho.map_nhds_eq hc.continuousAt, ← revolve_range]
  exact revolve_closed.isEmbedding.map_nhds_eq _

end ANNS.TorusHeight
