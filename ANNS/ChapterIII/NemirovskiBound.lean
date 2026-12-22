module

public import ANNS.ChapterIII.NemirovskiProfile

/-! # ANNS III.2.191. Uniform control of the boundary term using local division only at the zero level. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}
open Real (smoothTransition)
open MeasureTheory
variable {s r C : ℝ} {n : ℕ}
variable {P Q : X → ℝ}
variable (c : Continuous ψ) (k : IsCompact (slab ψ a)) (hc : Continuous P) (hd : Continuous Q)

def DividesNear (ψ Q : X → ℝ) : Prop :=
  ∀ x, ψ x = 0 → ∃ f : X → ℝ, ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, Q y = f y * ψ y

include c hd in
theorem DividesNear.local_bound (d : DividesNear ψ Q) (x : X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ y in 𝓝 x, |Q y| ≤ R * |ψ y| := by
  have u : ∃ f : X → ℝ, ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, Q y = f y * ψ y := by
    by_cases h : ψ x = 0
    · exact d _ h
    refine ⟨Q / ψ,hd.continuousAt.div c.continuousAt h,?_⟩
    filter_upwards [c.continuousAt.eventually_ne h] with y hy
    exact (div_mul_cancel₀ (Q y) hy).symm
  obtain ⟨f,g,e⟩ := u
  refine ⟨|f x| + 1,by positivity,?_⟩
  filter_upwards [e,g.abs.eventually (gt_mem_nhds (lt_add_one (|f x|)))] with y hy hl
  rw [hy,abs_mul]
  exact mul_le_mul_of_nonneg_right (le_of_lt hl) (abs_nonneg _)

include c hd in
theorem DividesNear.bound (d : DividesNear ψ Q) (h : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, |Q x| ≤ R * |ψ x| := by
  apply h.induction_on (p := fun S => ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ S, |Q x| ≤ R * |ψ x|)
  · exact ⟨0,le_rfl,by simp⟩
  · rintro _ _ e ⟨R,v,b⟩
    exact ⟨R,v,fun x hx => b x (e hx)⟩
  · rintro _ _ ⟨R,v,b⟩ ⟨T,_,j⟩
    refine ⟨max R T,v.trans (le_max_left _ _),fun x hx => ?_⟩
    rcases hx with hx|hx
    · exact (b x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    exact (j x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  intro x _
  obtain ⟨R,hR,q⟩ := d.local_bound c hd x
  exact ⟨_,mem_nhdsWithin_of_mem_nhds q,R,hR,fun _ h => h⟩

end ANNS.ChapterIII.Nemirovski
