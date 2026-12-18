module

public import Oka.NormalizeDualCut

/-! Division by the conductor generator measures the nonconstant part of a base element. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Conductor.DualCut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local notation "ι" => algebraMap R S
variable (C : DualCut R S)

abbrev const (x : R) := C.lift (C.base x)

theorem divisible (x : R) : ι C.d ∣ ι (x - C.const x) :=
  (C.divides _).mp (by rw [map_sub,const,C.right,sub_self])

def part (x : R) : S := Classical.choose (C.divisible x)

theorem mul_part (x : R) : ι C.d * C.part x = ι x - ι (C.const x) :=
  (Classical.choose_spec (C.divisible x)).symm.trans (map_sub _ _ _)

theorem part_lift (b : ℂ) : C.part (C.lift b) = 0 := by
  apply C.cancel
  rw [C.mul_part,const,C.right,sub_self,mul_zero]

theorem part_zero : C.part 0 = 0 := by
  simpa only [map_zero] using C.part_lift 0

theorem part_one : C.part 1 = 0 := by
  simpa only [map_one] using C.part_lift 1

theorem part_add (x y : R) : C.part (x + y) = C.part x + C.part y := by
  apply C.cancel
  rw [mul_add,C.mul_part,C.mul_part,C.mul_part]
  simp only [const,map_add]
  ring

theorem part_mul (x y : R) :
    C.part (x * y) = ι x * C.part y + ι (C.const y) * C.part x := by
  apply C.cancel
  rw [mul_add,mul_left_comm (ι C.d) (ι x),mul_left_comm (ι C.d) (ι (C.const y)),
    C.mul_part,C.mul_part,C.mul_part]
  simp only [const,map_mul]
  ring

theorem decomposed (z : S) : ∃ r : R, ι r = ι C.d * z ∧ C.base r = 0 ∧ C.part r = z := by
  obtain ⟨r,t⟩ := C.mul_in z
  have e := (C.divides r).mpr ⟨z,t⟩
  exact ⟨r,t,e,C.cancel (by rw [C.mul_part,const,e,map_zero,map_zero,sub_zero,t])⟩

theorem constant_iff (z : S) :
    (C.jet z).snd = 0 ↔ z ∈ Set.range ι := by
  constructor
  · intro h
    let b := (C.jet z).fst
    have k : z - ι (C.lift b) ∈ upper R S := by
      rw [← C.kernel,RingHom.mem_ker,map_sub,sub_eq_zero,C.constants,C.right]
      exact TrivSqZeroExt.ext rfl h
    obtain ⟨r,p⟩ := upper_range R S k
    exact ⟨r + C.lift b,by rw [map_add,p,sub_add_cancel]⟩
  rintro ⟨r,rfl⟩
  rw [C.constants]
  rfl
end Oka.Grauert.Normalize.Conductor.DualCut
