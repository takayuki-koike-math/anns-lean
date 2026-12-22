module

public import ANNSUedaBridge.HermanLegPath

/-! # ANNS III.3.11. Reducing the real part without changing the height. -/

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
def withinUnit (z : ℂ) : Prop := z.re ∈ Ico (0:ℝ) 1
def reduceUnit (z : ℂ) := z - (⌊z.re⌋:ℂ)

theorem reduceUnit_unit (z : ℂ) : withinUnit (reduceUnit z) := by
  rw [withinUnit,reduceUnit,sub_re,intCast_re]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem reduceUnit_band (h : z ∈ band t) : reduceUnit z ∈ band t := by
  simpa [band,reduceUnit] using h

theorem reduceUnit_add (z : ℂ) (e : ℤ) : reduceUnit (z+e) = reduceUnit z := by
  rw [reduceUnit,add_re,intCast_re,Int.floor_add_intCast,Int.cast_add,reduceUnit]
  abel

theorem reduceUnit_shift (z : ℂ) : reduceUnit z + (⌊z.re⌋:ℂ) = z := sub_add_cancel _ _

theorem BandLift.reduce (a : BandLift V F s) (h : z ∈ band s) :
    F (reduceUnit z) + (⌊z.re⌋:ℂ) = F z := by
  rw [← a.shift (reduceUnit_band h),reduceUnit_shift]

theorem BandLift.reduce_map (a : BandLift V F s) (h : z ∈ band s) :
    reduceUnit (F (reduceUnit z)) = reduceUnit (F z) ∧
    ⌊(F (reduceUnit z)).re⌋ + ⌊z.re⌋ = ⌊(F z).re⌋ := by
  rw [← a.reduce h,reduceUnit_add,add_re,intCast_re,Int.floor_add_intCast]
  exact ⟨rfl,rfl⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
