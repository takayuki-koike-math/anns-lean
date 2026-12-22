module

public import ANNSUedaBridge.DynamicsLogConverse

/-! # ANNS III.3.8. Existence and uniqueness of the Boettcher coordinate -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


open Boettcher

/-- ANNS III.3.8, including uniqueness for the *chosen* root, as an
equality of germs. No polynomial hypothesis or univalence of f is needed. -/
theorem theorem_3_8 (hd : 2 ≤ d) (hf : Leading f d a) (hc : c^(d-1) = a) :
    ∃ h, Coordinate f d c h ∧ ∀ k, Coordinate f d c k → k =ᶠ[𝓝 0] h := by
  have hn : c ≠ 0 := by
    intro e
    exact hf.1 (by rw [← hc,e,zero_pow (show d - 1 ≠ 0 by omega)])
  obtain ⟨u,hu,hu0,eqn⟩ := hf.log_form
  have sol := solve hf.analytic (hf.zero hd) (hf.attracting hd) hu hu0 hd
  refine ⟨_,from_solution hd hc eqn sol,fun k hk => ?_⟩
  obtain ⟨s,hs,he⟩ := via_solution hd hc hn hf.analytic (hf.zero hd) hu hu0 eqn hk
  have v := unique hf.analytic (hf.zero hd) (hf.attracting hd) hd hs sol
  filter_upwards [he,v] with z e w
  rw [e,scale,scale,w]

theorem Coordinate.local_inverse (hφ : Coordinate f d c h) (hc : c ≠ 0) :
    ∃ b : Germ, (b.e : ℂ → ℂ) = h :=
  Germ.represents hφ.analytic hφ.zero (hφ.first.trans_ne hc)

theorem iterate_power (n d : ℕ) (w : ℂ) :
    (fun z : ℂ => z ^ d)^[n] w = w ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ',comp_apply,ih,pow_succ,pow_mul]

end
end ANNS.ChapterIII.Dynamics
