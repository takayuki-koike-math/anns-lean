module

public import Oka.NormalizeConductorIdeal
public import Oka.NormalizeFirstJet

/-! A conductor generated upstairs by a regular element with constant base image in a dual-number quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Conductor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000


structure DualCut (R S : Type) [CommRing R] [CommRing S] [Algebra R S] where
  injective : Function.Injective (algebraMap R S)
  d : R
  regular : algebraMap R S d ∈ nonZeroDivisors S
  principal : upper R S = Ideal.span {algebraMap R S d}
  base : R →+* ℂ
  lift : ℂ →+* R
  right : ∀ c, base (lift c) = c
  jet : S →+* DualNumber ℂ
  surjective : Function.Surjective jet
  kernel : RingHom.ker jet = upper R S
  constants : ∀ r, jet (algebraMap R S r) = (base r,0)

namespace DualCut
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local notation "ι" => algebraMap R S
variable (C : DualCut R S)

theorem lower_ker : lower R S = RingHom.ker C.base := by
  ext x
  change ι x ∈ upper R S ↔ _
  rw [← C.kernel,RingHom.mem_ker,C.constants,RingHom.mem_ker]
  exact ⟨fun e => congrArg TrivSqZeroExt.fst e,fun e => TrivSqZeroExt.ext e rfl⟩

theorem in_lower : C.d ∈ lower R S := by
  change ι C.d ∈ upper R S
  rw [C.principal]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem base_d : C.base C.d = 0 := by
  have h := C.in_lower
  rw [C.lower_ker] at h
  exact h

theorem mul_in (z : S) : ι C.d * z ∈ Set.range ι :=
  (lower_iff R S _).mp C.in_lower z

theorem cancel {u v : S} (e : ι C.d * u = ι C.d * v) : u = v := by
  apply sub_eq_zero.mp
  apply mem_nonZeroDivisors_iff_right.mp C.regular
  rw [mul_comm,mul_sub,e,sub_self]

theorem divides (x : R) : C.base x = 0 ↔ ι C.d ∣ ι x := by
  rw [← RingHom.mem_ker,← C.lower_ker]
  change ι x ∈ upper R S ↔ _
  rw [C.principal,Ideal.mem_span_singleton]

theorem square_le : (lower R S) ^ 2 ≤ Ideal.span {C.d} := by
  rw [sq]
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  rw [C.lower_ker] at hx hy
  obtain ⟨b,e⟩ := (C.divides x).mp hx
  obtain ⟨c,f⟩ := (C.divides y).mp hy
  obtain ⟨r,g⟩ := C.mul_in (b * c)
  exact Ideal.mem_span_singleton.mpr ⟨r,C.injective (by rw [map_mul,map_mul,e,f,g]; ring)⟩
end DualCut
end Oka.Grauert.Normalize.Conductor
