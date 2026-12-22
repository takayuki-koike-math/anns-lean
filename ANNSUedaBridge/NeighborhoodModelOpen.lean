module

public import ANNSUedaBridge.NeighborhoodModelDefinition

/-! # ANNS IV.1.1–6. Maps with image in an open subspace -/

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

/-- Set-theoretic containment of the image in a given open. -/
def Inside (a : T ⟶ R) (U : Opens R.space) : Prop := ∀ x, a.val.base x ∈ U

theorem Inside.smaller {a : T ⟶ R} (h : Inside a U) (e : U ≤ V) : Inside a V :=
  fun x => e (h x)

theorem Inside.comp {a : T ⟶ R} (h : Inside a U) (b : S ⟶ T) : Inside (b ≫ a) U :=
  fun x => h (b.val.base x)

theorem Inside.inf {a : T ⟶ R} (h : Inside a U) (k : Inside a V) : Inside a (U ⊓ V) :=
  fun x => ⟨h x,k x⟩

theorem inside_inclusion {U V : Opens R.space} (h : U ≤ V) : Inside (R.inclusion U) V :=
  fun x => h x.property

theorem image_subset (a : T ⟶ R) (h : Inside a U) :
    range a.val.base ⊆ range (R.inclusion U).val.base := by
  rw [OpenLift.incl_range]
  rintro _ ⟨x,rfl⟩
  exact h x

def into (a : T ⟶ R) (h : Inside a U) : T ⟶ R.restrict U :=
  OpenLift.factor _ _ (image_subset a h)

theorem into_comp (a : T ⟶ R) (h : Inside a U) :
    into a h ≫ R.inclusion U = a :=
  OpenLift.factor_comp _ _ _

theorem into_base (a : T ⟶ R) (h : Inside a U) (z : T.space) :
    ((into a h).val.base z).val = a.val.base z :=
  congrArg (fun f : T ⟶ R => f.val.base z) (into_comp a h)

theorem into_unique (a : T ⟶ R) (h : Inside a U) {v : T ⟶ R.restrict U}
    (e : v ≫ R.inclusion U = a) : into a h = v := by
  let := OpenLift.mono (R.inclusion U)
  exact (cancel_mono (R.inclusion U)).mp ((into_comp a h).trans e.symm)

theorem into_pre (a : T ⟶ R) (h : Inside a U) (b : S ⟶ T) :
    into (b ≫ a) (h.comp b) = b ≫ into a h :=
  into_unique _ _ (by rw [Category.assoc,into_comp])

def inclusionLE (e : U ≤ V) : R.restrict U ⟶ R.restrict V :=
  into (R.inclusion U) (inside_inclusion e)

theorem inclusionLE_comp (e : U ≤ V) :
    inclusionLE (R:=R) e ≫ R.inclusion V = R.inclusion U := into_comp _ _

theorem into_inclusion (a : T ⟶ R) (h : Inside a U) (e : U ≤ V) :
    into a h ≫ inclusionLE e = into a (h.smaller e) :=
  (into_unique _ _ (by rw [Category.assoc,inclusionLE_comp,into_comp])).symm

end ANM
end
end ANNS.ChapterIV