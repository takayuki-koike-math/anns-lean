module

public import ANNSUedaBridge.FiniteJetTransition

/-! # ANNS IV.2.21–22. The inverse system of finite jet sheaves and the canonical cone -/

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


open CategoryTheory.Limits

def transition (J : DefiningIdeal R) (C : Set R.space) (h : m ≤ n) :
    sheaf J n C ⟶ sheaf J m C :=
  ⟨{app := fun V => CommRingCat.ofHom (recut J h V.unop)
    naturality := by intros; rfl}⟩

def diagram (J : DefiningIdeal R) (C : Set R.space) :
    ℕᵒᵖ ⥤ (TopCat.of C).Sheaf CommRingCat.{0} where
  obj n := sheaf J n.unop C
  map i := transition J C i.unop.le
  map_id _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact recut_self
  map_comp i j := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fun s => (recut_comp j.unop.le i.unop.le s).symm

def projection (J : DefiningIdeal R) (C : Set R.space) (n : ℕ) :
    Model.completed J C ⟶ sheaf J n C :=
  ⟨{app := fun V => CommRingCat.ofHom (truncate J n V.unop)
    naturality := by intros; rfl}⟩

def cone (J : DefiningIdeal R) (C : Set R.space) : Cone (diagram J C) where
  pt := Model.completed J C
  π :=
    { app := fun n => projection J C n.unop
      naturality := by
        intro n m i
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext V
        apply CommRingCat.hom_ext
        apply RingHom.ext
        exact fun s => (recut_truncate i.unop.le s).symm }

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
