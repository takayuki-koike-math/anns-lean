module

public import Oka.AnalyticSpaceOpenLift
public import Oka.AnalyticSpaceOpenImmersion

/-! Open subspaces as analytic spaces with the original nilpotent structure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Locality Stein.Open


namespace OpenPart
variable {W X Y Z : AnalyticSpace}
variable (U : Opens X)

theorem bijective (x : U) : Function.Bijective (pullAt (lifting U) x) := by
  rw [stalk_iso]
  exact (fromOpen X.R U x).symm.bijective

def space : AnalyticSpace where
  carrier := U
  compact_neighbourhoods := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  A := onOpen X.A U
  atlas := sub_atlas X.atlas U
  R := Open.ring U X.R
  T := openThick X.T U
  scalars := subScalars U X.scalars
  presented := X.presented.pull (linear U) (fun x => (bijective U x).2)
  coherent := Open.coherent U X.coherent

def inclusion : space U ⟶ X := ⟨incMap U,hol U,lifting U,linear U⟩

theorem immersion : OpenImmersion (inclusion U) :=
  ⟨U.isOpen.isOpenEmbedding_subtypeVal,bijective U⟩

instance mono : Mono (inclusion U) := (immersion U).mono

theorem range : Set.range (inclusion U).base = U := Subtype.range_val

def lift (f : Y ⟶ X) (h : ∀ y, f.base y ∈ U) : Y ⟶ space U :=
  (immersion U).descend f (fun y => (range U).ge (h y))

@[reassoc] theorem lift_comp (f : Y ⟶ X) (h : ∀ y, f.base y ∈ U) :
    lift U f h ≫ inclusion U = f :=
  (immersion U).descend_comp f _

theorem lift_base (f : Y ⟶ X) (h : ∀ y, f.base y ∈ U) (y : Y) :
    (lift U f h).base y = (⟨f.base y,h y⟩ : U) :=
  Subtype.ext (base_apply (lift_comp U f h) y)
end OpenPart
end Oka.Grauert.AnalyticSpace
