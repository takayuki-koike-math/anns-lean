module

public import ANNSUedaBridge.HermanStripSufficient

/-! # ANNS III.3.11. A uniform strip from neighborhoods of the unit interval. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {H J : ℂ → ℂ}

theorem compact_period {P : ℂ → Prop}
    (a : ∀ x : ℝ, x ∈ Icc (0:ℝ) 1 → ∀ᶠ z in 𝓝 (x:ℂ), P z) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ band t, ∃ w ∈ band t, P w ∧ ∃ n : ℤ, z = w+n := by
  let K : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
  have c : IsCompact K := isCompact_Icc.image continuous_ofReal
  have u : K ⊆ interior {z | P z} := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (a x hx)
  obtain ⟨t,p,b⟩ := c.exists_cthickening_subset_open isOpen_interior u
  refine ⟨t,p,fun z hz => ?_⟩
  let x := Int.fract z.re
  let w := (x:ℂ) + ↑z.im*I
  have k : (x:ℂ) ∈ K := ⟨x,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,rfl⟩
  have l : w ∈ closedBall (x:ℂ) t := by
    simpa [w,mem_closedBall,dist_eq_norm,norm_mul] using (show |z.im| ≤ t from hz)
  refine ⟨w,?_,interior_subset (b (closedBall_subset_cthickening k _ l)),⌊z.re⌋,?_⟩
  · simpa [w,band] using hz
  · unfold w x
    rw [add_right_comm,← ofReal_intCast,← ofReal_add,Int.fract_add_floor,re_add_im]

theorem periodic_strip {P : ℂ → Prop} (u : ∀ x : ℝ, ∀ᶠ z in 𝓝 (x:ℂ), P z)
    (v : ∀ z, P z → ∀ n : ℤ, P (z+n)) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ band t, P z := by
  obtain ⟨t,p,b⟩ := compact_period fun x _ => u x
  refine ⟨t,p,fun z hz => ?_⟩
  obtain ⟨w,_,q,n,rfl⟩ := b z hz
  exact v w q n

end Herman
end
end ANNS.ChapterIII.Dynamics
