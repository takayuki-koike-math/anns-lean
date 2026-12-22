module

public import ANNSUedaBridge.FormalAdicCriteria
public import ANNS.ChapterIII.IdealRestrictionExact
public import ANNS.ChapterIII.CartanSpace
public import Oka.CoverOpenStein

/-! # ANNS IV.2.18. Cartan B lifts sections through every finite analytic thickening on the same Stein open -/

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

namespace OpenTower

open Oka.Grauert Oka.Stein

variable (h : IsComplexSpace R) (s : SteinOpen (ThickModel.functions h) B)
include s

theorem lift_sections {S : ShortComplex (SheafOfModules.{0} (ComplexGeometry.structureSheaf R))}
    (e : S.ShortExact) (k : Coherent S.X₁) :
    Surjective (Oka.Transfer.action S.g B) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  have u := Perfect.acyclic (ThickModel.thickening h) ((coherent_iff_oka _).mp k) s
    1 Nat.one_pos
  have t := Oka.Cartan.lift_of_vanish (Open.shortExact B (under_exact e)) u
  change Surjective (Oka.Transfer.action S.g (Open.up B ⊤)) at t
  rwa [show Open.up B ⊤ = B from le_antisymm (Open.up_le B) (Open.up_top B)] at t

/-- The defining-ideal exact sequence for the empty extra vanishing locus
is precisely the quotient sequence for the closed immersion. -/
theorem lift_restriction (hj : J.IsCoherent) :
    Surjective (J.restriction B) := by
  have v := lift_sections h s (IdealComparison.shortExact J ∅) hj
  intro a
  have ha : a ∈ (IdealComparison.below J ∅).onOpen (J.pre B) := by
    rw [IdealComparison.below,vanishing_iff]
    simp
  let t : Coherence.Sec (IdealComparison.imageModule J ∅) B := ⟨a, ha⟩
  obtain ⟨b,hb⟩ := v t
  exact ⟨b.val, congrArg (fun z : Coherence.Sec (IdealComparison.imageModule J ∅) B => z.val) hb⟩

theorem lift_thick (hj : J.IsCoherent) (n : ℕ) :
    Surjective ((thick J n).restriction B) :=
  lift_restriction h s (coherent_power h hj (n+1))

end OpenTower

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
