module

public import Oka.NormalizeDualCutDivision

/-! The transverse quotient of the smaller ring is a second dual-number algebra. -/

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

def cut : R →+* DualNumber ℂ where
  toFun x := (C.base x,(C.jet (C.part x)).snd)
  map_zero' := by rw [C.part_zero,map_zero,map_zero]; rfl
  map_one' := by rw [C.part_one,map_one,map_zero]; rfl
  map_add' x y := by rw [C.part_add,map_add,map_add]; rfl
  map_mul' x y := by
    rw [C.part_mul,map_mul,map_add,map_mul,map_mul,C.constants,C.constants,const,C.right]
    refine TrivSqZeroExt.ext rfl ?_
    change C.base x * (C.jet (C.part y)).snd + 0 * (C.jet (C.part y)).fst +
        (C.base y * (C.jet (C.part x)).snd + 0 * (C.jet (C.part x)).fst) =
      C.base x * (C.jet (C.part y)).snd + (C.jet (C.part x)).snd * C.base y
    rw [zero_mul,zero_mul,add_zero,add_zero,mul_comm (C.base y)]

theorem cut_apply (x : R) : C.cut x = (C.base x,(C.jet (C.part x)).snd) := rfl

theorem cut_lift (b : ℂ) : C.cut (C.lift b) = (b,0) := by
  rw [cut_apply,C.part_lift,map_zero,C.right]
  rfl

theorem cut_onto : Function.Surjective C.cut := by
  rintro ⟨a,b⟩
  obtain ⟨z,t⟩ := C.surjective (0,b)
  obtain ⟨r,_,e,d⟩ := C.decomposed z
  refine ⟨C.lift a + r,?_⟩
  rw [map_add,C.cut_lift,C.cut_apply,e,d,t]
  exact TrivSqZeroExt.ext (add_zero a) (zero_add b)

theorem cut_kernel : RingHom.ker C.cut = Ideal.span {C.d} := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,C.cut_apply]
  constructor
  · intro h
    have p : C.base x = 0 := congrArg TrivSqZeroExt.fst h
    have t : (C.jet (C.part x)).snd = 0 := congrArg TrivSqZeroExt.snd h
    obtain ⟨r,q⟩ := (C.constant_iff _).mp t
    exact ⟨r,C.injective (by rw [map_mul,q,C.mul_part,const,p,map_zero,map_zero,sub_zero])⟩
  rintro ⟨r,rfl⟩
  have p : C.base (C.d * r) = 0 := by rw [map_mul,C.base_d,zero_mul]
  refine TrivSqZeroExt.ext p ((C.constant_iff _).mpr ⟨r,C.cancel ?_⟩)
  rw [C.mul_part,const,p,map_zero,map_zero,sub_zero,map_mul]

def dual : (R ⧸ Ideal.span {C.d}) ≃+* DualNumber ℂ :=
  (Ideal.quotEquivOfEq C.cut_kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective C.cut_onto)

theorem dual_mk (r : R) : C.dual (Ideal.Quotient.mk _ r) = C.cut r := rfl

theorem strict : Ideal.span {C.d} < lower R S := by
  refine lt_of_le_not_ge (Ideal.span_le.mpr (singleton_subset_iff.mpr C.in_lower)) fun h => ?_
  obtain ⟨r,t⟩ := C.cut_onto (0,1)
  have u : C.base r = 0 := congrArg TrivSqZeroExt.fst t
  have l := h (show r ∈ lower R S by rw [C.lower_ker]; exact u)
  rw [← C.cut_kernel,RingHom.mem_ker,t] at l
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg TrivSqZeroExt.snd l)
end Oka.Grauert.Normalize.Conductor.DualCut
