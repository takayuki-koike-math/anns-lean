module

public import ANNSUedaBridge.FormalSameSupportProposition
public import ANNSUedaBridge.FormalColimitUniversal

/-! # ANNS IV.2.23. Determination by analytic germs on a nilpotent test space -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

/-- On the n-th intrinsic stage of any source, the pullback kills the
(n+1)-st power of the intrinsic ideal of the target. -/
theorem kills_stage (f : S ⟶ T) (n : ℕ) :
    (thick (Intrinsic.ideal T) n).Vanishes
      ((thick (Intrinsic.ideal S) n).inclusionMap ≫ f) :=
  (DefiningIdeal.pulls_iff _ _ _).mp (pulls_power (Intrinsic.preserve f) (n+1))

variable (r : IsComplexSpace R) (hj : J.IsCoherent)
    {u : T ⟶ object J} {x : T.space} {p : J.base}
    (hu : (thick (Intrinsic.ideal (object J)) n).Vanishes u)

include r hj hu in
theorem kills_kernel (e : u.val.base x = p) :
    RingHom.ker (reduction J p n) ≤ RingHom.ker (pullAt u e) := by
  subst p
  have h := ((thick (Intrinsic.ideal (object J)) n).vanishes_stalk u).mp hu x
  rw [thick,power_at] at h
  exact (kernel_intrinsic_le r hj _ _).trans h

theorem finite_approximation (p : J.base) (a : Stalk J p) (n : ℕ) :
    ∃ b : LocalRing R p.val, reduction J p n (Model.entry J p b) = reduction J p n a := by
  obtain ⟨b,h⟩ := Ideal.Quotient.mk_surjective (reduction J p n a)
  exact ⟨b,(reduction_entry b n).trans h⟩

include r hj hu in
theorem pull_approximation (e : u.val.base x = p) {a b : Stalk J p}
    (eq : reduction J p n a = reduction J p n b) :
    pullAt u e a = pullAt u e b := by
  rw [← sub_eq_zero,← map_sub]
  exact RingHom.mem_ker.mp (kills_kernel r hj hu e
    (RingHom.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr eq))))

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
