module

public import ANNSUedaBridge.WeldingTwoSides

/-! # ANNS III.3.11. A single direction pushes a whole neighborhood strictly outwards. -/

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

theorem JordanDisk.both_sides (p : JordanDisk f) (hx : x ∈ edge f) :
    ∃ (a : ℂ) (r : ℝ), 0 < r ∧ ∀ᶠ y in 𝓝 x, Separated f a y r ∧
      shift y a (-r) ∈ domain f ∧ shift y a r ∉ domain f := by
  obtain ⟨z,hz,rfl⟩ := hx
  let d := velocity f z/(I*z)
  have u : velocity f z ≠ 0 := p.loop.regular _ hz
  have w : d ≠ 0 := div_ne_zero u (mul_ne_zero Complex.I_ne_zero (unit_ne hz))
  have k : d*z = velocity f z/I := by
    have := unit_ne hz
    unfold d
    field_simp
  have q := p.outward hz w (derivative_inside p.disc hz
    (trace_deriv hz ((p.loop.curve z hz).differentiableAt (by simp)).hasDerivAt))
  rw [k] at q
  obtain ⟨r,⟨s,b⟩,i⟩ := (((p.loop.separated hz).and q).and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)).exists
  have t := p.negative (mem_image_of_mem f hz) i s b
  exact ⟨_,r,i,s.and (((shift_source _ _).continuousAt.eventually_mem
    (p.open_domain.mem_nhds t)).and (p.moves b))⟩

theorem JordanDisk.local_push (p : JordanDisk f) (hx : x ∈ edge f) :
    ∃ (a : ℂ) (r : ℝ), 0 < r ∧ ∀ᶠ y in 𝓝 x, y ∉ domain f →
      ∀ t ∈ Ioc (0:ℝ) r, shift y a t ∉ filled f := by
  obtain ⟨a,r,hr,c⟩ := p.both_sides hx
  refine ⟨a,r,hr,?_⟩
  filter_upwards [c] with y v q t ht h
  obtain ⟨d,hd,e⟩ := p.cross (neg_nonpos.mpr hr.le) v.2.1 (by rwa [shift_zero])
  obtain ⟨k,hk,m⟩ := p.cross_rev ht.2 h v.2.2
  have eq := v.1 d ⟨hd.1,hd.2.trans hr.le⟩ k
    ⟨(neg_nonpos.mpr hr.le).trans (ht.1.le.trans hk.1),hk.2⟩ e m
  exact (hd.2.trans_lt (ht.1.trans_le hk.1)).ne eq

end Welding
end
end ANNS.ChapterIII.Dynamics
