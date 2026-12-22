module

public import ANNSUedaBridge.WeldingCrossing

/-! # ANNS III.3.11. A short line in a fixed direction meets the boundary at most once. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}

open Complex (I)

def Separated (f : ℂ → ℂ) (a y : ℂ) (r : ℝ) : Prop :=
  ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r,
    shift y a s ∈ edge f → shift y a t ∈ edge f → s = t

theorem shift_tangent (hd : d ≠ 0) (z : ℂ) (t : ℝ) :
    alongTangent d (shift z (d/I) t) = alongTangent d z := by
  have q : (t:ℂ)*(d/I)/d = (t:ℂ)/I := by field_simp
  rw [alongTangent,alongTangent,shift,add_div,q,Complex.add_re,Complex.div_re]
  simp

theorem Loop.separated (p : Loop f) (hx : x ∈ rim) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 (f x), Separated f (velocity f x/I) y r := by
  obtain ⟨V,m,q⟩ := p.projection hx
  let a := velocity f x/I
  have b : velocity f x ≠ 0 := p.regular x hx
  have v : a ≠ 0 := div_ne_zero b Complex.I_ne_zero
  let H (z : ℂ × ℝ) := shift z.1 a z.2
  have c : Continuous H := by unfold H shift;fun_prop
  have l : V ∈ 𝓝 (H (f x,0)) := by simpa only [H,shift_zero] using m
  obtain ⟨δ,hδ,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.continuousAt l)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  filter_upwards [closedBall_mem_nhds (f x) hδ] with y hy
  have j (s : ℝ) (hs : s ∈ Icc (-r) r) : shift y a s ∈ V := by
    apply w (a := (y,s))
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero]
    exact ⟨hy,(abs_le.mpr hs).trans hr.2.le⟩
  intro s hs t ht i k
  have e := q (show shift y a s ∈ V ∩ edge f from ⟨j s hs,i⟩)
    (show shift y a t ∈ V ∩ edge f from ⟨j t ht,k⟩)
    ((shift_tangent b y s).trans (shift_tangent b y t).symm)
  exact Complex.ofReal_injective (mul_right_cancel₀ v (add_left_cancel e))

end Welding
end
end ANNS.ChapterIII.Dynamics
