module

public import ANNS.ChapterIII.FiberMajorant

/-! # ANNS III.2.206. Positive and negative powers after the distance loss -/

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

def Inside (A D : Opens ℂ) (ρ : ℝ) : Prop :=
  D ≤ A ∧ 0 < ρ ∧ ∀ w ∈ D, ∃ R, Radius A R ∧ ‖w‖ < ρ * R

theorem Shrink.Controlled.positive (h : Q.Controlled A δ b₀)
    (p : Inside A D (Rate.alpha δ)) (i : Q.Index) :
    ControlledTail (Q.patch i) D δ (fun n => b₀ (↑(n+1 : ℕ)) (Q.tag i)) id := by
  intro w hw
  obtain ⟨R,r,l⟩ := p.2.2 w hw
  obtain ⟨C,hC,k⟩ := h R r
  refine ⟨R⁻¹,inv_pos.mpr r.1,?_,C,hC,?_⟩
  · rw [id,← div_eq_inv_mul]
    exact (div_lt_iff₀ r.1).mpr l
  intro n x hx
  simpa only [Int.natAbs_natCast,zpow_neg,zpow_natCast,inv_pow] using
    k (↑(n+1 : ℕ)) i x hx

theorem arbitrarily_small_radius (r : Radial A) {T : ℝ} (h : 0 < T) :
    ∃ R, Radius A R ∧ R < T := by
  let R := min (baseRadius A) (T/2)
  have hR : 0 < R := lt_min r.base.1 (half_pos h)
  refine ⟨R,⟨hR,r.le r.base (Complex.ofReal_ne_zero.mpr hR.ne') ?_⟩,
    (min_le_right _ _).trans_lt (half_lt_self h)⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact min_le_left _ _

theorem Shrink.Controlled.negative (h : Q.Controlled A δ b₀)
    (r : Radial A) (p : Inside A D (Rate.alpha δ)) (hz : (0 : ℂ) ∉ D) (i : Q.Index) :
    ControlledTail (Q.patch i) D δ (fun n => b₀ (.negSucc n) (Q.tag i)) Inv.inv := by
  intro w hw
  have t : 0 < ‖w‖ := norm_pos_iff.mpr (fun e => hz (e ▸ hw))
  obtain ⟨R,q,l⟩ := arbitrarily_small_radius r (mul_pos p.2.1 t)
  obtain ⟨C,hC,k⟩ := h R q
  refine ⟨R,q.1,?_,C,hC,?_⟩
  · rw [norm_inv,← div_eq_mul_inv]
    exact (div_lt_iff₀ t).mpr l
  intro n x hx
  have e : -(Int.negSucc n) = ↑(n+1 : ℕ) := by omega
  rw [← zpow_natCast,← e]
  exact k (.negSucc n) i x hx

end ANNS.ChapterIII.FiberExpansion.Overlap

