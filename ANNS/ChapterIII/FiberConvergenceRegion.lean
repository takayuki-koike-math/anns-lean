module

public import ANNS.ChapterIII.FiberLaurentPrimitive

/-! # ANNS III.2.206. Exact domains of normal convergence, including the open endpoint -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2240000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {ρ : ℝ} {Q : Shrink U}

open Kazama Kazama.Suspension

theorem Inside.full (r : Radial A) : Inside A A 1 := by
  refine ⟨le_rfl,one_pos,?_⟩
  intro w hw
  by_cases h : w = 0
  · exact ⟨_,r.base,by rw [h,norm_zero,one_mul];exact r.base.1⟩
  obtain ⟨R,hR,l⟩ := (r.contains hw h).out
  exact ⟨R,l,by rwa [one_mul]⟩

theorem Inside.unbounded (hρ : 0 < ρ) (h : ∀ R : ℝ, 0 < R → (R:ℂ) ∈ A) :
    Inside A A ρ := by
  refine ⟨le_rfl,hρ,?_⟩
  intro w _
  obtain ⟨R,hR⟩ := exists_gt (‖w‖ / ρ)
  have t : 0 < R := lt_of_le_of_lt (by positivity) hR
  exact ⟨R,⟨t,h R t⟩,(div_lt_iff₀' hρ).mp hR⟩

theorem Inside.plane (hρ : 0 < ρ) : Inside ⊤ ⊤ ρ :=
  unbounded hρ (fun _ _ => trivial)

theorem Inside.punctured (hρ : 0 < ρ) : Inside starPlane starPlane ρ :=
  unbounded hρ (fun _ hR => star_mem.mpr (Complex.ofReal_ne_zero.mpr hR.ne'))

theorem Inside.disk (b : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hρ : ρ ≤ 1) (k : s ≤ ρ * r) : Inside (disc b r) (disc b s) ρ := by
  have l : s ≤ r := k.trans (mul_le_of_le_one_left hr.le hρ)
  have t : 0 < ρ := pos_of_mul_pos_left (hs.trans_le k) hr.le
  refine ⟨fun _ hw => mem_disc.mpr ⟨(mem_disc.mp hw).1.trans_le l,(mem_disc.mp hw).2⟩,t,?_⟩
  intro w hw
  obtain ⟨R,d,p⟩ := exists_between ((div_lt_iff₀' t).mpr ((mem_disc.mp hw).1.trans_le k))
  have a : 0 < R := lt_of_le_of_lt (by positivity) d
  refine ⟨R,⟨a,from_star (Complex.ofReal_ne_zero.mpr a.ne') ?_⟩,(div_lt_iff₀' t).mp d⟩
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]

end ANNS.ChapterIII.FiberExpansion.Overlap
