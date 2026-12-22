module

public import ANNSUedaBridge.ClosedSteinFill

/-! # ANNS IV.2.17. Successive restriction with prescribed lower image -/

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

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem lift_step (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    {r : ℕ} {s : Fin r → Ringed.Sections R.space B} (g : Generators J s) (d : m ≤ n)
    (u : SteinAt h B m) (v : SteinAt h B n) (t : Full J B) (z : sectionAt R m B)
    (e : (horizontal J m).val.app (op B) z = component J m B t) :
    ∃ y : sectionAt R n B, (horizontal J n).val.app (op B) y = component J n B t ∧
      (vertical R d).val.app (op B) y = z :=
  fill_sections (horizontal J n) (horizontal J m) (vertical R d) (down J d) (square J d) B
    (horizontal_surjective h hj v) (kernel_lift h hj g d u v)
    (component J n B t) z (e.trans (component_down J d t).symm)

theorem vertical_comp (R : LocRingSpC) {k : ℕ} (d : k ≤ m) (e : m ≤ n) :
    vertical R e ≫ vertical R d = vertical R (d.trans e) := by
  rw [← cancel_epi (project (layer R n)),← Category.assoc,vertical_eq,
    vertical_eq,vertical_eq]

theorem vertical_self (R : LocRingSpC) (m : ℕ) :
    vertical R (le_refl m) = 𝟙 _ := by
  rw [← cancel_epi (project (layer R m)),vertical_eq,Category.comp_id]


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
