module

public import ANNSUedaBridge.HermanStripExtend

/-! # ANNS III.3.11. Thin strips map to arbitrarily thin strips. -/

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

structure BandLift (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  hol : AnalyticOnNhd ℂ F (band r)
  axis : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)

theorem exists_band (u : AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ) :
    ∃ (r : ℝ) (H : ℂ → ℂ), BandLift V H r := by
  obtain ⟨r,H,p,d,q⟩ := analytic_strip u
  exact ⟨r,H,p,d,q⟩

theorem BandLift.shift (a : BandLift V F r) (hz : z ∈ band r) (n : ℤ) :
    F (z+n) = F z+n := by
  have p : Periodic (fun x : ℝ => F (z+x) - x) 1 := by
    intro x
    dsimp only
    rw [ofReal_add,ofReal_one,← add_assoc,lift_period a.pos.le a.hol _ a.axis _
      (shifted hz x)]
    abel
  have j : F (z+n) - n = F z := by simpa using p.int_mul n 0
  exact sub_eq_iff_eq_add.mp j

theorem BandLift.thinner (a : BandLift V F r) (p : 0 < R) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ MapsTo F (band s) (strip R) := by
  have q (x : ℝ) : ∀ᶠ z in 𝓝 (x:ℂ), z ∈ band r ∧ F z ∈ strip R := by
    have u : F x ∈ strip R := by rw [a.axis]; exact strip_axis p _
    have w := (a.hol _ (real_mem a.pos.le x)).continuousAt
    filter_upwards [(strip_open _).mem_nhds (strip_axis a.pos x),
      w.eventually ((strip_open _).mem_nhds u)] with z hz v
    exact ⟨(show |z.im| < r from hz).le,v⟩
  obtain ⟨t,o,d⟩ := periodic_strip q (by
    rintro z ⟨b,c⟩ n
    rw [a.shift b n]
    simpa [band,strip] using (And.intro b c))
  exact ⟨min t r,lt_min o a.pos,min_le_right _ _,
    fun z hz => (d z (band_mono (min_le_left _ _) hz)).2⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
