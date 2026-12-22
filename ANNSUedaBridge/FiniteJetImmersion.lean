module

public import ANNSUedaBridge.FiniteJetCenter
public import ANNS.ChapterIII.ClosedUniversal
public import ANNS.ChapterIII.ClosedStalkCriterion

/-! # ANNS IV.2.4. Canonical inclusions of the numbered finite neighborhoods -/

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
namespace JetStage


theorem vanishes (J : DefiningIdeal R) (h : m ≤ n) :
    (thick J n).Vanishes (thick J m).inclusionMap := by
  intro B s hs
  apply ((thick J m).kernel_iff s).mpr
  intro y hy
  exact Ideal.pow_le_pow_right (Nat.succ_le_succ h) (hs y hy)

def inclusion (J : DefiningIdeal R) (h : m ≤ n) :
    (thick J m).object ⟶ (thick J n).object :=
  (thick J n).lift _ (vanishes J h)

theorem inclusion_over (J : DefiningIdeal R) (h : m ≤ n) :
    inclusion J h ≫ (thick J n).inclusionMap = (thick J m).inclusionMap :=
  (thick J n).lift_comp _ _

theorem inclusion_id (J : DefiningIdeal R) (m : ℕ) :
    inclusion J (le_refl m) = 𝟙 _ := by
  apply (cancel_mono (thick J m).inclusionMap).mp
  rw [inclusion_over,Category.id_comp]

theorem inclusion_comp (J : DefiningIdeal R) {l : ℕ} (i : l ≤ m) (j : m ≤ n) :
    inclusion J i ≫ inclusion J j = inclusion J (i.trans j) := by
  apply (cancel_mono (thick J n).inclusionMap).mp
  rw [Category.assoc,inclusion_over,inclusion_over,inclusion_over]

theorem inclusion_base (J : DefiningIdeal R) (h : m ≤ n) :
    (inclusion J h).val.base =
      sameCenter (R:=R) ((thick_support J m).trans (thick_support J n).symm) := by
  apply ConcreteCategory.hom_ext
  intro y
  exact Subtype.ext ((thick J n).lift_base _ (vanishes J h) y)

theorem closed_inclusion (J : DefiningIdeal R) (h : m ≤ n) :
    ClosedEmbedding.Presentation (inclusion J h) := by
  apply ClosedCriterion.presentation
  · rw [inclusion_base]
    exact (Homeomorph.setCongr ((thick_support J m).trans
      (thick_support J n).symm)).isClosedEmbedding
  intro p
  have d : Surjective ((inclusion J h ≫ (thick J n).inclusionMap).val.stalkMap p) := by
    rw [inclusion_over]
    exact (thick J m).germRestrict_surjective p
  change Surjective (((inclusion J h).val ≫ (thick J n).inclusionMap.val :
    (thick J m).object.space ⟶ R.space).stalkMap p) at d
  rw [LocallyRingedSpace.stalkMap_comp] at d
  intro b
  obtain ⟨a,k⟩ := d b
  exact ⟨_,(show (inclusion J h).val.stalkMap p
    ((thick J n).inclusionMap.val.stalkMap ((inclusion J h).val.base p) a) = b from k)⟩

def spaces (J : DefiningIdeal R) : ℕ ⥤ LocRingSpC where
  obj n := (thick J n).object
  map i := inclusion J i.le
  map_id n := inclusion_id J n
  map_comp i j := (inclusion_comp J i.le j.le).symm

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
