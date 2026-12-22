module

public import ANNSUedaBridge.WeldingSeparation

/-! # ANNS III.3.11. Orientation of a conformal welding from opposite sides. -/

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

/-- No sign of a boundary derivative is assumed. The inward and outward rays
and the minimum modulus principle determine it. -/
theorem DisjointSides.angular (m : DisjointSides f g) (p : Outer g)
    (hx : x ∈ rim) (hy : y ∈ rim) (v : f x = g y)
    (u : HasDerivWithinAt f d inside x) (w : HasDerivWithinAt g e outside y)
    (r : d ≠ 0) (s : e ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x*(e⁻¹*d) = (t:ℂ)*y := by
  have j := unit_ne hy
  let c := x*(e⁻¹*d)/y
  have h : c ≠ 0 := div_ne_zero (mul_ne_zero (unit_ne hx) (mul_ne_zero (inv_ne_zero s) r)) j
  have q : ∀ a : ℂ, 0 < a.re → 0 ≤ (a*c).re := by
    intro a ha
    by_contra! l
    have t : 0 < (-(a*c)).re := by rw [Complex.neg_re]; exact neg_pos.mpr l
    apply m.separation p hy hx v u w s t ha
    unfold c
    field_simp
  obtain ⟨t,i,b⟩ := half_plane q h
  exact ⟨t,i,(div_eq_iff j).mp b⟩

theorem DisjointSides.positive (m : DisjointSides f g) (p : Outer g)
    (t : MapsTo k rim rim) (eqn : EqOn f (g ∘ k) rim) (l : DifferentiableOn ℂ k rim)
    (u : ∀ x ∈ rim, ∃ d, d ≠ 0 ∧ HasDerivWithinAt f d inside x)
    (w : ∀ y ∈ rim, ∃ e, e ≠ 0 ∧ HasDerivWithinAt g e outside y) :
    Positive k := by
  intro x hx
  obtain ⟨d,r,v⟩ := u _ hx
  obtain ⟨e,s,q⟩ := w _ (t hx)
  obtain ⟨b,hb,j⟩ := m.angular p hx (t hx) (eqn hx) v q r s
  refine ⟨b,e⁻¹*d,hb,?_,j⟩
  have i := (l _ hx).hasDerivWithinAt
  have a := (q.mono rim_out).comp x i t
  have b := tangent hx (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall fun _ hz => eqn hz)) (v.mono rim_in) a
  rwa [b,inv_mul_cancel_left₀ s]

end Welding
end
end ANNS.ChapterIII.Dynamics
