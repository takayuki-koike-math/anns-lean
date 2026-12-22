module

public import ANNSUedaBridge.HermanLegStrip

/-! # ANNS III.3.11. Travel by an arbitrary number of unit translations before reaching the right end. -/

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
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem OrbitChart.horizontal (c : OrbitChart A F G K) (l : t ≤ 2)
    (v : z ∈ band t) (h : 0 ≤ z.re) (i : z.re + n ≤ A+1/1000) :
    Leg G (shrink A * t) (K z) (K (z+n)) n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact Leg.nil (c.start l ⟨h,by simpa using i⟩ v)
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc] at i
    have a : z.re+n ≤ A+1/1000 := by linarith
    have y : z+n ∈ band t := by simpa [band] using v
    have b : (z+n).re ∈ Icc 0 (A+1/1000) := by
      rw [add_re,natCast_re]
      exact ⟨by positivity,a⟩
    have f : (z+n).re+1 ≤ A+1/1000 := by rwa [add_re,natCast_re]
    have w := c.flat (z+n) b.1 f (band_mono l y)
    rw [Nat.cast_succ,← add_assoc]
    exact (ih a).append (Leg.single (c.start l b y)
      (c.start l (by rw [add_re,one_re]; exact ⟨by linarith [b.1],f⟩)
        (by simpa [band] using y)) w)

theorem OrbitChart.wrap (c : OrbitChart A F G K) (l : t ≤ 2) (h : withinUnit z)
    (v : z ∈ band t) (w : F z ∈ band t) (p : 1 ≤ (F z).re) :
    Leg G (shrink A * t) (K (F z-1)) (K z+1) 1 := by
  have a := band_mono l v
  refine Leg.single (c.start l ?_ ?_) ?_ (c.turn _ h a (band_mono l w) p)
  · rw [sub_re,one_re]
    exact ⟨sub_nonneg.mpr p,(c.limits h a).2⟩
  · simpa [band] using w
  simpa [band] using c.beginAt l h v
end Herman
end
end ANNS.ChapterIII.Dynamics
