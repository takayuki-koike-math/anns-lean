module

public import ANNSUedaBridge.HermanLegHorizontal

/-! # ANNS III.3.11. The zero-step and positive-step cases of one crossing. -/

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
theorem OrbitChart.returns (c : OrbitChart A F G K) (l : t ≤ 2) :
    OrbitReturn F G K t (shrink A * t) := by
  refine ⟨fun _ i h => c.beginAt l i h,?_⟩
  intro z i h w
  have a := band_mono l h
  have b := band_mono l w
  obtain ⟨p,q⟩ := c.limits i a
  rcases lt_or_ge (F z).re 1 with e|e
  · have u : ⌊(F z).re⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨p.le,e⟩
    refine ⟨0,by simp [u],?_⟩
    rw [reduceUnit,u,Int.cast_zero,sub_zero,← c.seam _ i a b e]
    exact Leg.nil (c.beginAt l ⟨p.le,e⟩ w)
  obtain ⟨n,r⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr e).ne'
  rw [Nat.succ_eq_add_one] at r
  have g : ((n+1:ℕ):ℤ) = ⌊(F z).re⌋ := by rw [← r,Int.natCast_floor_eq_floor p.le]
  have m : reduceUnit (F z)+n = F z-1 := by
    rw [reduceUnit,← g]
    push_cast
    ring
  have y : (reduceUnit (F z)).re+n ≤ A+1/1000 := by
    rw [← natCast_re,← add_re,m,sub_re,one_re]
    exact q
  have v := c.horizontal l (reduceUnit_band w) (reduceUnit_unit _).1 y
  rw [m] at v
  exact ⟨_,g,v.append (c.wrap l i h w e)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
