module

public import ANNS.ChapterIII.SerrePolarStep

/-! # ANNS III.2.132. Comparison of continuous seminorms by finite nets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- The q-unit ball admits finite p-nets at every positive scale. -/
def FiniteNets (p q : Seminorm ℂ E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Finite I) (a : I → E),
    ∀ x, q x ≤ 1 → ∃ i, p (x - a i) ≤ ε

variable [TopologicalSpace E] [PolynormableSpace ℂ E]

theorem IsSchwartz.finiteNets (s : IsSchwartz E) {p : Seminorm ℂ E} (a : Continuous p) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ p ≤ q ∧ FiniteNets p q := by
  classical
  obtain ⟨V,v,t⟩ := s _ (Seminorm.ball_mem_nhds a one_pos)
  obtain ⟨r,b,d⟩ := unit_in_nhds v
  refine ⟨p ⊔ r,a.sup b,le_sup_left,fun ε hε => ?_⟩
  obtain ⟨I,i,f,e⟩ := t (ε:ℂ)⁻¹
  let code : V → I := fun x => f x.val
  let : Finite (range code) := (Set.toFinite _).to_subtype
  let u : range code → V := fun j => j.property.choose
  refine ⟨range code,inferInstance,fun j => (u j).val,fun x hx => ?_⟩
  let y : V := ⟨x,d x ((le_sup_right : r ≤ p ⊔ r) x |>.trans hx)⟩
  let j : range code := ⟨code y,y,rfl⟩
  refine ⟨j,?_⟩
  have he : code (u j) = j.val := j.property.choose_spec
  have h := p.mem_ball_zero.mp (e x y.property _ (u j).property he.symm)
  rw [map_smul_eq_mul,norm_inv,Complex.norm_of_nonneg hε.le,inv_mul_lt_iff₀ hε,mul_one] at h
  exact h.le

end ANNS.ChapterIII.SupportDuality
