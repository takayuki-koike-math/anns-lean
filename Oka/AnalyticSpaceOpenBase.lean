module

public import Oka.AnalyticSpaceOpenIso

/-! Stability of open immersions and construction of their analytic inverse images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace OpenImmersion
open OpenPart
variable {i : Z ⟶ Y} (a : OpenImmersion i)

def image : Opens Y := ⟨Set.range i.base,a.embedding.isOpen_range⟩

def ontoImage : Z ⟶ space a.image :=
  lift a.image i (fun z => Set.mem_range_self z)

theorem image_comp : a.ontoImage ≫ inclusion a.image = i := lift_comp _ _ _

theorem realizes : IsIso a.ontoImage := by
  have h : OpenImmersion a.ontoImage := by
    apply (immersion a.image).of_comp
    rw [a.image_comp]
    exact a
  apply h.surjective_iso
  intro p
  obtain ⟨z,e⟩ := p.property
  exact ⟨z,(immersion a.image).embedding.injective ((base_apply a.image_comp z).trans e)⟩

variable (f : X ⟶ Y)
abbrev inverse := pre f.base a.image
abbrev source := space (a.inverse f)
abbrev projection := inclusion (a.inverse f)
def map : a.source f ⟶ Z :=
  a.descend (a.projection f ≫ f) (fun p => p.property)

theorem square : a.projection f ≫ f = a.map f ≫ i :=
  (a.descend_comp (a.projection f ≫ f) (fun (p : a.source f) => p.property)).symm

theorem lands (s : PullbackCone f i) (p : s.pt) : s.fst.base p ∈ a.inverse f :=
  ⟨s.snd.base p,(base_apply s.condition p).symm⟩

def coneLift (s : PullbackCone f i) : s.pt ⟶ a.source f :=
  lift _ s.fst (a.lands f s)

theorem cone_fst (s : PullbackCone f i) : a.coneLift f s ≫ a.projection f = s.fst :=
  lift_comp _ _ _

theorem cone_snd (s : PullbackCone f i) : a.coneLift f s ≫ a.map f = s.snd := by
  let _ := a.mono
  apply (cancel_mono i).mp
  rw [Category.assoc,← a.square,← Category.assoc,a.cone_fst,s.condition]

theorem isPullback : IsPullback (a.projection f) (a.map f) f i :=
  ⟨⟨a.square f⟩,⟨PullbackCone.IsLimit.mk (a.square f) (a.coneLift f) (a.cone_fst f)
    (a.cone_snd f) (fun s _ h _ => (cancel_mono (a.projection f)).mp
      (h.trans (a.cone_fst f s).symm))⟩⟩

include a in
theorem stable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} (sq : IsPullback j g f i) :
    OpenImmersion j := by
  have t := a.isPullback f
  exact (IsPullback.isoIsPullback_hom_fst X Z sq t) ▸
    ((immersion (a.inverse f)).comp (of_iso (IsPullback.isoIsPullback X Z sq t)))
end OpenImmersion
end Oka.Grauert.AnalyticSpace
