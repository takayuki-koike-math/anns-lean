module

public import ANNSUedaBridge.DynamicsBoettcher

/-! # ANNS III.3.8. The local conjugacy for every superattracting fixed point -/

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


/-- Uniqueness at a fixed leading root is stated in theorem_3_8. -/
theorem superattracting_normal_form (hf : Fixed f) (hs : Superattracting f) :
    ∃ (d : ℕ) (a : ℂ) (b : Germ), 2 ≤ d ∧ Leading f d a ∧
      b.multiplier ^ (d-1) = a ∧ Coordinate f d b.multiplier b.e := by
  obtain ⟨d,hd,a,he⟩ := hf.leading hs
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < d - 1 by omega)
  have hn : c ≠ 0 := by
    intro e
    exact he.1 (by rw [← hc,e,zero_pow (show d - 1 ≠ 0 by omega)])
  obtain ⟨h,u,_⟩ := theorem_3_8 hd he hc
  obtain ⟨b,rfl⟩ := u.local_inverse hn
  exact ⟨d,a,b,hd,he,by rw [Germ.multiplier,u.first,hc],by rw [Germ.multiplier,u.first];exact u⟩

theorem Coordinate.iterates (hc : Coordinate f d c h) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (hs : Attracting f) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ n : ℕ, h (f^[n] z) = h z ^ (d ^ n) := by
  obtain ⟨q,hq,h1⟩ := exists_between hs
  obtain ⟨r,hr,e,_,v⟩ := contraction_disc hf h0 hq hc.equation
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have k : h (f (f^[n] z)) = h (f^[n] z) ^ d :=
      e (iterates_small ((norm_nonneg _).trans hq.le) h1 v hz n).1
    rw [iterate_succ',comp_apply,k,ih,pow_succ,pow_mul]

/-- The coordinate from (251) is the inverse of a Schroeder coordinate. -/
abbrev Linearizing := Koenigs.Linearizing

theorem mini_3_9 :
    Linearizing (fun z => 3*z - 4*z^3) 3 Complex.sin ∧
    ∀ z : ℂ, 3 * Complex.sin z - 4 * Complex.sin z ^ 3 = Complex.sin (3*z) :=
  Koenigs.mini_3_9

theorem theorem_3_10_i (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : deriv f 0 = μ)
    (hn : μ ≠ 0) (hs : ‖μ‖ ≠ 1) :
    ∃ h, Linearizing f μ h ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] h :=
  Koenigs.theorem_3_10_i ha h0 hd hn hs

end
end ANNS.ChapterIII.Dynamics
