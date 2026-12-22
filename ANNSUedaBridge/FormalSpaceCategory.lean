module

public import ANNSUedaBridge.FormalSpaceJetMap
public import ANNS.ChapterIII.VanishingCongruence

/-! # ANNS IV.2.18. The full subcategory of formal complex spaces and its intrinsic thickenings (IV.2.11) -/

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
namespace Intrinsic
open JetStage


abbrev formalSpaces : ObjectProperty LocRingSpC := IsFormal
abbrev FCS := formalSpaces.FullSubcategory
abbrev forgetful : FCS ⥤ LocRingSpC := formalSpaces.ι

def definition_2_11 : forgetful.FullyFaithful := formalSpaces.fullyFaithfulι

def embed : CpxSp ⥤ FCS where
  obj X := ⟨X.obj,example_2_9 X.property⟩
  map f := ObjectProperty.homMk f.hom

def fullyFaithful : embed.FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem preserve {S : LocRingSpC} (f : R ⟶ S) : (ideal R).Pulls (ideal S) f :=
  vanishing_pull f fun _ _ => trivial

def thicken (n : ℕ) : FCS ⥤ CpxSp where
  obj X := ⟨stage X.obj n,X.property.finite n⟩
  map f := ObjectProperty.homMk (jetMap (preserve f.hom) n)
  map_id X := CpxSp.inclusion.map_injective (jetMap_id (ideal X.obj) n)
  map_comp f g := CpxSp.inclusion.map_injective (jetMap_comp (preserve f.hom) (preserve g.hom) n)

def transition (h : m ≤ n) : thicken m ⟶ thicken n where
  app X := ObjectProperty.homMk (JetStage.inclusion (ideal X.obj) h)
  naturality _ _ f := CpxSp.inclusion.map_injective (jetMap_natural (preserve f.hom) h).symm

def immersion (n : ℕ) : thicken n ⋙ CpxSp.inclusion ⟶ forgetful where
  app X := (thick (ideal X.obj) n).inclusionMap
  naturality _ _ f := jetMap_over (preserve f.hom) n

end Intrinsic
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
