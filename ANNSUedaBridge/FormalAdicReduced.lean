module

public import ANNSUedaBridge.FormalAdicComparison

/-! # ANNS IV.2.18. Contracting the powers of the intrinsic ideal to the ambient analytic stalk -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

abbrev reducedIdeal (J : DefiningIdeal R) := vanishing R J.support

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

theorem reduced_coherent : (reducedIdeal J).IsCoherent :=
  theorem_2_163 h (AnalyticGeometry.analytic_support J hj.1)

omit h in
theorem reduced_support : (reducedIdeal J).support = J.support :=
  support_vanishing (AnalyticGeometry.analytic_support J hj.1)

theorem reduced_at (x : R.space) :
    (reducedIdeal J).atPoint x = (J.atPoint x).radical :=
  sheaf_stalk h J hj.1 x

theorem image_reduced (p : J.base) :
    ((reducedIdeal J).atPoint p.val).map (Model.entry J p) = vanishingIdeal J p := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr
    (fun a t => (entry_vanishing J p a).mpr t)) ?_
  intro a ha
  obtain ⟨b,e⟩ := Ideal.Quotient.mk_surjective (reduction J p 0 a)
  have t : a - Model.entry J p b ∈ RingHom.ker (reduction J p 0) := by
    rw [RingHom.mem_ker, map_sub, reduction_entry, sub_eq_zero]
    exact e.symm
  have u := (vanishingIdeal J p).sub_mem ha (at_intrinsic J h hj p 0 t)
  rw [sub_sub_cancel] at u
  have hb : b ∈ (reducedIdeal J).atPoint p.val := (entry_vanishing J p b).mp u
  have r : J.atPoint p.val ≤ (reducedIdeal J).atPoint p.val := by
    rw [reduced_at h hj]
    exact Ideal.le_radical
  rw [← extended_eq_zero_kernel h hj] at t
  have v := (((reducedIdeal J).atPoint p.val).map (Model.entry J p)).add_mem
    (Ideal.map_mono r t) (Ideal.mem_map_of_mem _ hb)
  rwa [sub_add_cancel] at v

theorem entry_power (p : J.base) (n : ℕ) (a : LocalRing R p.val) :
    Model.entry J p a ∈ vanishingIdeal J p ^ (n+1) ↔
      a ∈ (reducedIdeal J).atPoint p.val ^ (n+1) := by
  constructor
  · intro e
    have u := Ideal.mem_map_of_mem (reduction J p n) e
    rw [Ideal.map_pow, image_intrinsic h hj, ← Ideal.map_pow, reduction_entry] at u
    have v : J.atPoint p.val ^ (n+1) ≤ (reducedIdeal J).atPoint p.val ^ (n+1) := by
      rw [reduced_at h hj]
      exact Ideal.pow_right_mono Ideal.le_radical _
    rw [← Ideal.mem_comap, Ideal.comap_map_mk v] at u
    exact u
  · intro e
    rw [← image_reduced h hj, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ e

theorem approx_intrinsic (p : J.base) (n : ℕ) (a : Stalk J p) :
    ∃ b, Model.entry J p b - a ∈ vanishingIdeal J p ^ (n+1) := by
  obtain ⟨b,t⟩ := Ideal.Quotient.mk_surjective (reduction J p n a)
  refine ⟨b,kernel_intrinsic_le h hj p n ?_⟩
  rw [RingHom.mem_ker,map_sub,reduction_entry,sub_eq_zero]
  exact t

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
