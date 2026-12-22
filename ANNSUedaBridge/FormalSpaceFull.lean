module

public import ANNSUedaBridge.FormalSpaceNilpotent
public import ANNS.ChapterIII.NilradicalSheaf

/-! # ANNS IV.2.18. Completion on the entire underlying space of a complex space, without a uniform nilpotence exponent -/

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


variable {A B : Opens J.base} {p : J.base}

theorem entry_surjective (p : J.base) (e : ∀ᶠ x in 𝓝 p.val, (J.atPoint x)^(n+1) = ⊥) :
    Surjective (Model.entry J p) := by
  intro a
  obtain ⟨x,v⟩ := Ideal.Quotient.mk_surjective (reduction J p n a)
  exact ⟨x,detects_germs p e ((reduction_entry x n).trans v)⟩

theorem nilpotent_near (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : J.support = Set.univ) (x : R.space) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 x, (J.atPoint y)^(n+1) = ⊥ := by
  have e : (DefiningIdeal.zero R).support ⊆ J.support := by rw [u];exact subset_univ _
  obtain ⟨n,t⟩ := at_point h hj.1 (DefiningIdeal.zero_coherent h.coherent).1 e x
  refine ⟨n,?_⟩
  filter_upwards [t] with y b
  rw [DefiningIdeal.zero_atPoint] at b
  exact bot_unique ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans b)

theorem full_iso (h : IsComplexSpace R) (hj : J.IsCoherent) (u : J.support = Set.univ) :
    IsIso (inclusionMap J) := by
  apply (isIso_criterion J u).mpr
  intro p
  obtain ⟨n,e⟩ := nilpotent_near h hj u p.val
  exact ⟨entry_injective J p h,entry_surjective p e⟩

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
