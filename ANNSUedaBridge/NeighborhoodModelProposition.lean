module

public import ANNSUedaBridge.NeighborhoodModelCenter

/-! # ANNS IV.1.1–6. Stalk and section criteria for the ideal condition -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

/-- On each stalk of an open subspace, restriction of the ideal amounts
to restriction of a *single* germ from the ambient ideal. -/
theorem restricted_at (I : DefiningIdeal R) (U : Opens R.space) (p : (R.restrict U).space)
    (z : LocalRing (R.restrict U) p) :
    z ∈ (extendIdeal (R.inclusion U) I).atPoint p ↔
      ∃ t ∈ I.atPoint p.val, (R.inclusion U).val.stalkMap p t = z := by
  let i := R.inclusion U
  have h : IsIso (i.val.stalkMap p) := inferInstanceAs (IsIso (i.val.toHom.stalkMap p))
  rw [extended_stalk]
  exact Ideal.mem_map_iff_of_surjective (i.val.stalkMap p).hom
    (ConcreteCategory.bijective_of_isIso (i.val.stalkMap p)).2

/-- The explicit germ test in Definition IV.1.3. -/
theorem definition_1_3 {U : Opens A.X.space} (f : A.X.restrict U ⟶ B.X) :
    Respects A.I B.I (A.X.inclusion U) f ↔
      ∀ p : (A.X.restrict U).space, ∀ z ∈ B.I.atPoint (f.val.base p),
        ∃ t ∈ A.I.atPoint p.val, (A.X.inclusion U).val.stalkMap p t = f.val.stalkMap p z := by
  rw [Respects,below_pulls,DefiningIdeal.pulls_germs]
  exact forall_congr' fun p => forall_congr' fun z =>
    imp_congr_right fun _ => restricted_at A.I U p _

/-- Equivalently test the pullback of sections on every open of the target. -/
theorem definition_1_3_sections {U : Opens A.X.space} (f : A.X.restrict U ⟶ B.X) :
    Respects A.I B.I (A.X.inclusion U) f ↔
      ∀ (V : Opens B.X.space) (s : Sections B.X.space V), s ∈ B.I.onOpen V →
        f.val.c.app (op V) s ∈
          (extendIdeal (A.X.inclusion U) A.I).onOpen ((Opens.map f.val.base).obj V) :=
  below_pulls f _ _

end ANM
end
end ANNS.ChapterIV