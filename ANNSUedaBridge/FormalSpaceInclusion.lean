module

public import ANNSUedaBridge.FormalSpaceLocalRing

/-! # ANNS IV.2.18. The canonical morphism of locally ringed spaces and its analytic stalk map -/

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


variable {A B : Opens J.base} {p : J.base}

variable (J)

abbrev space : LocallyRingedSpace.{0} :=
  locallyRinged J.base (Model.completed J J.support) (local_stalk J)

abbrev direct : R.space.toTopCat.Sheaf CommRingCat.{0} :=
  (TopCat.Sheaf.pushforward CommRingCat J.j).obj (Model.completed J J.support)

def ambientHom : R.space.presheaf ⟶ (direct J).obj where
  app U := CommRingCat.ofHom (Model.restrictAnalytic J J.support U.unop)
  naturality := by
    intro U V i
    apply ConcreteCategory.hom_ext
    intro s
    exact Model.restrictAnalytic_map J J.support i.unop s

def ambient : (space J).toRingedSpace ⟶ R.space.toRingedSpace :=
  definition_3_92 J.j (ObjectProperty.homMk (ambientHom J))

theorem ambient_stalk (p : J.base) :
    ((ambient J).hom.stalkMap p).hom = Model.entry J p := by
  apply RingHom.ext
  intro a
  obtain ⟨B,h,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  exact (PresheafedSpace.stalkMap_germ_apply (ambient J).hom B p h s).trans
    (Model.entry_germ J p h s).symm

def map : space J ⟶ R.space :=
  localMorph (ambient J) fun q => by rw [ambient_stalk];exact entry_local J q

theorem stalkMap (p : J.base) (x : LocalRing R p.val) :
    (map J).stalkMap p x = Model.entry J p x :=
  DFunLike.congr_fun (ambient_stalk J p) x

def scalar : ℂ →+* Ringed.Sections (space J) ⊤ :=
  (Model.restrictAnalytic J J.support ⊤).comp R.scalar

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
