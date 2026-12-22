module

public import ANNSUedaBridge.FormalSpaceDefinition
public import ANNS.ChapterIII.SubspaceMap

/-! # ANNS IV.2.18. Functoriality of closed jets for ideal-preserving morphisms -/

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


variable {S T : LocRingSpC} {I : DefiningIdeal S} {K : DefiningIdeal T}
  {f : R ⟶ S} {g : S ⟶ T}

theorem pulls_power (v : J.Pulls I f) (n : ℕ) :
    (powerIdeal J n).Pulls (powerIdeal I n) f := by
  apply (DefiningIdeal.pulls_germs _ _ _).mpr
  intro p
  rw [power_at,power_at]
  have e : Ideal.map (f.val.stalkMap p).hom (I.atPoint (f.val.base p)) ≤ J.atPoint p :=
    Ideal.map_le_iff_le_comap.mpr (fun z => (J.pulls_germs I f).mp v p z)
  have d := Ideal.pow_right_mono e n
  rw [← Ideal.map_pow] at d
  exact fun z h => Ideal.map_le_iff_le_comap.mp d h

theorem pulls_id (J : DefiningIdeal R) : J.Pulls J (𝟙 R) := fun _ _ h => h

theorem pulls_comp (u : J.Pulls I f) (v : I.Pulls K g) : J.Pulls K (f ≫ g) :=
  fun A s e => u _ _ (v A s e)

def jetMap (v : J.Pulls I f) (n : ℕ) : (thick J n).object ⟶ (thick I n).object :=
  (thick J n).induced _ f (pulls_power v (n+1))

theorem jetMap_over (v : J.Pulls I f) (n : ℕ) :
    jetMap v n ≫ (thick I n).inclusionMap = (thick J n).inclusionMap ≫ f :=
  (thick J n).induced_comp _ _ _

theorem jetMap_id (J : DefiningIdeal R) (n : ℕ) : jetMap (pulls_id J) n = 𝟙 _ := by
  apply (cancel_mono (thick J n).inclusionMap).mp
  rw [jetMap_over,Category.id_comp,Category.comp_id]

theorem jetMap_comp (u : J.Pulls I f) (v : I.Pulls K g) (n : ℕ) :
    jetMap (pulls_comp u v) n = jetMap u n ≫ jetMap v n := by
  apply (cancel_mono (thick K n).inclusionMap).mp
  rw [jetMap_over,Category.assoc,jetMap_over,← Category.assoc (jetMap u n),jetMap_over,Category.assoc]

theorem jetMap_natural (v : J.Pulls I f) (h : m ≤ n) :
    inclusion J h ≫ jetMap v n = jetMap v m ≫ inclusion I h := by
  apply (cancel_mono (thick I n).inclusionMap).mp
  rw [Category.assoc,jetMap_over,← Category.assoc,inclusion_over,
    Category.assoc,inclusion_over,jetMap_over]

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
