module

public import ANNSUedaBridge.FormalSpaceRadical

/-! # ANNS IV.2.18. The image of the intrinsic ideal at any finite level and the criterion for a power to vanish -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable (h : IsComplexSpace R) (hj : J.IsCoherent)

include h hj in
theorem image_intrinsic (p : J.base) (n : ℕ) :
    (vanishingIdeal J p).map (reduction J p n) =
    ((vanishing R J.support).atPoint p.val).map (Tower.take (J.atPoint p.val) n) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a e
    obtain ⟨t,u⟩ := Ideal.Quotient.mk_surjective (reduction J p n a)
    have d : Model.entry J p t - a ∈ RingHom.ker (reduction J p n) := by
      rw [RingHom.mem_ker,map_sub,reduction_entry,sub_eq_zero]
      exact u
    have v := (vanishingIdeal J p).add_mem (at_intrinsic J h hj p n d) e
    rw [sub_add_cancel] at v
    rw [Ideal.mem_comap,← u]
    exact Ideal.mem_map_of_mem _ ((entry_vanishing J p t).mp v)
  apply Ideal.map_le_iff_le_comap.mpr
  intro a e
  rw [Ideal.mem_comap,← reduction_entry (J:=J) (p:=p)]
  exact Ideal.mem_map_of_mem _ ((entry_vanishing J p a).mpr e)

theorem map_eq_bot_iff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) :
    I.map f = ⊥ ↔ I ≤ RingHom.ker f :=
  (eq_bot_iff.trans Ideal.map_le_iff_le_comap)

include h hj in
theorem intrinsic_power (p : J.base) (n m : ℕ) :
    (vanishingIdeal J p)^m ≤ RingHom.ker (reduction J p n) ↔
      ((vanishing R J.support).atPoint p.val)^m ≤ (J.atPoint p.val)^(n+1) := by
  rw [← map_eq_bot_iff,Ideal.map_pow,image_intrinsic h hj,← Ideal.map_pow,map_eq_bot_iff]
  exact forall_congr' fun x => forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
