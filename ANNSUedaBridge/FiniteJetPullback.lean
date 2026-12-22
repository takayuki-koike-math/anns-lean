module

public import ANNSUedaBridge.FiniteJetImmersion

/-! # ANNS IV.2.4. Pullback between local rings with specified source and target points -/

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


variable {S T : LocRingSpC} {y : S.space} {z : T.space}

def pullAt (f : R ⟶ S) (e : f.val.base x = y) : LocalRing S y →+* LocalRing R x := by
  subst y
  exact (f.val.stalkMap x).hom

theorem pullAt_comp (f : R ⟶ S) (g : S ⟶ T) (u : R ⟶ T) (w : f ≫ g = u)
    (e : f.val.base x = y) (d : g.val.base y = z) (k : u.val.base x = z) :
    (pullAt f e).comp (pullAt g d) = pullAt u k := by
  subst u y z
  exact (congrArg CommRingCat.Hom.hom
    (LocallyRingedSpace.stalkMap_comp f.val g.val x)).symm

theorem pullAt_id (x : R.space) :
    pullAt (𝟙 R) (x:=x) (y:=x) rfl = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (LocallyRingedSpace.stalkMap_id R.space x)

theorem pullAt_local (f : R ⟶ S) (e : f.val.base x = y) : IsLocalHom (pullAt f e) := by
  subst y
  exact f.val.prop x

theorem pullAt_germ (f : R ⟶ S) (e : f.val.base x = y) {B : Opens S.space}
    (u : y ∈ B) (s : Ringed.Sections S.space B) :
    pullAt f e (germAt S u s) =
      germAt R (U:=(Opens.map f.val.base).obj B) (x:=x) (show f.val.base x ∈ B from e.symm ▸ u)
        (f.val.c.app (op B) s) := by
  subst y
  exact PresheafedSpace.stalkMap_germ_apply f.val.toHom B x u s

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
