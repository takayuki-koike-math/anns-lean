module

public import ANNSUedaBridge.FiniteJetInclusionMap
public import ANNS.ChapterIII.SpaceLocalRings
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import ANNSUedaBridge.AdicRingTower

/-! # ANNS IV.2.18. The ambient analytic local ring embeds into the stalk of the completed sheaf -/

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


theorem proper (J : DefiningIdeal R) (p : J.base) : J.atPoint p.val ≠ ⊤ :=
  J.mem_support.mp p.property

theorem separated (J : DefiningIdeal R) (p : J.base) (h : IsComplexSpace R) :
    IsHausdorff (J.atPoint p.val) (LocalRing R p.val) :=
  letI := h.noetherian p.val
  IsHausdorff.of_isLocalRing _ _ (proper J p)

theorem entry_injective (J : DefiningIdeal R) (p : J.base) (h : IsComplexSpace R) :
    Injective (Model.entry J p) :=
  letI := separated J p h
  Model.injective_of_separated J p (Tower.separated _)

theorem jet_nontrivial (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    Nontrivial (Jet (J.atPoint p.val) n) :=
  Ideal.Quotient.nontrivial_iff.mpr (fun e => proper J p (top_unique
    (e.ge.trans (Ideal.pow_le_self (Nat.succ_ne_zero n)))) )

theorem jet_local (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    IsLocalRing (Jet (J.atPoint p.val) n) :=
  letI := jet_nontrivial J p n
  IsLocalRing.of_surjective' (Tower.take _ n) Ideal.Quotient.mk_surjective

theorem take_local (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    IsLocalHom (Tower.take (J.atPoint p.val) n) :=
  letI := jet_nontrivial J p n
  IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

theorem unit_up (J : DefiningIdeal R) (p : J.base) (h : m ≤ n)
    (a : Jet (J.atPoint p.val) n) (u : IsUnit (lower _ h a)) : IsUnit a := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ((take_local J p m).map_nonunit x u).map (Tower.take _ n)

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
