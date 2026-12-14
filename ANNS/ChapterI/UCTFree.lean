module

public import ANNS.ChapterI.UCTLeading

/-! # Submodules of free modules over a PID are free, without a rank bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function
open scoped TensorProduct
universe u v w

namespace ANNS.PIDSubmodule

open Module Submodule.IsPrincipal
variable {R B ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup B] [Module R B] [LinearOrder ι] (b : Basis ι R B) (P : Submodule R B)

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem max_coord (x : P) (h : x ≠ 0) :
    ∃ i, x ∈ through b P i ∧ coord b P i x ≠ 0 := by
  have hn : (b.repr x.val).support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    exact fun e ↦ h (Subtype.ext (b.repr.injective (e.trans (map_zero _).symm)))
  refine ⟨_,?_,Finsupp.mem_support_iff.mp (Finset.max'_mem _ hn)⟩
  intro j hj
  by_contra hx
  exact (not_le.mpr hj) (Finset.le_max' _ j (Finsupp.mem_support_iff.mpr hx))

omit [IsDomain R] in
theorem spanning [WellFoundedLT ι] : ⊤ ≤ Submodule.span R (Set.range (col b P)) := by
  let L := Submodule.span R (Set.range (col b P))
  suffices H : ∀ i, ∀ x ∈ through b P i, coord b P i x ≠ 0 → x ∈ L by
    intro x _
    by_cases hx : x = 0
    · exact hx.symm ▸ L.zero_mem
    obtain ⟨i,hi,hn⟩ := max_coord b P x hx
    exact H i x hi hn
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro x hx hn
    obtain ⟨r,hr⟩ := (mem_iff_eq_smul_generator (coeffIdeal b P i)).mp
      (show coord b P i x ∈ coeffIdeal b P i from ⟨x,hx,rfl⟩)
    rw [← coord_lead] at hr
    have hi : coord b P i (lead b P i) ≠ 0 := by
      intro h
      rw [h,smul_zero] at hr
      exact hn hr
    have hv : r • lead b P i ∈ L :=
      L.smul_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    let y := x - r • lead b P i
    suffices hy : y ∈ L by simpa [y] using L.add_mem hy hv
    by_cases hy : y = 0
    · exact hy.symm ▸ L.zero_mem
    obtain ⟨j,hj,hne⟩ := max_coord b P y hy
    refine ih j ?_ y hj hne
    rcases lt_trichotomy j i with h | rfl | h
    · exact h
    · exact (hne (by dsimp [y]; rw [map_sub,map_smul,hr,sub_self])).elim
    · exact (hne ((through b P i).sub_mem hx
        ((through b P i).smul_mem r (through_lead b P i)) j h)).elim

/-- The subgroup theorem used on the images of the singular differentials. -/
theorem free [Module.Free R B] : Module.Free R P := by
  let α := Module.Free.ChooseBasisIndex R B
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT α := IsWellOrder.wf (r := WellOrderingRel)
  let c : Basis α R B := Module.Free.chooseBasis R B
  exact Module.Free.of_basis (Basis.mk (independent c P) (spanning c P))

end ANNS.PIDSubmodule
