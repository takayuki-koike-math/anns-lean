module

public import ANNSUedaBridge.FiniteJetInclusionMap

/-! # ANNS IV.2.4. The cone of completed local rings over the stalks of all finite jets -/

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

open TopCat.Presheaf

def stalks (p : C) : (TopCat.of C).Sheaf CommRingCat.{0} ⥤ CommRingCat.{0} :=
  sheafToPresheaf _ _ ⋙ stalkFunctor (X:=TopCat.of C) CommRingCat p

def finiteStalks (J : DefiningIdeal R) (p : C) := diagram J C ⋙ stalks (R:=R) p

def evaluation (J : DefiningIdeal R) (n : ℕ) (p : C) :
    Tower.Limit (J.atPoint p.val) →+* (presheaf J n C).stalk p :=
  (stalkEquiv J n p).symm.toRingHom.comp (level _ n)

theorem read_evaluation (J : DefiningIdeal R) (n : ℕ) (p : C)
    (a : Tower.Limit (J.atPoint p.val)) :
    stalkEquiv J n p (evaluation J n p a) = level _ n a :=
  (stalkEquiv J n p).apply_symm_apply _

theorem eval_transition (J : DefiningIdeal R) (h : m ≤ n) (p : C)
    (a : Tower.Limit (J.atPoint p.val)) :
    ((stalkFunctor (X:=TopCat.of C) CommRingCat p).map
      (transition J C h).hom) (evaluation J n p a) = evaluation J m p a := by
  apply (stalkEquiv J m p).injective
  rw [transition_value,read_evaluation,read_evaluation,compat]

def ringCone (J : DefiningIdeal R) (p : C) : Cone (finiteStalks J p) where
  pt := CommRingCat.of (Tower.Limit (J.atPoint p.val))
  π :=
    { app := fun n => CommRingCat.ofHom (evaluation J n.unop p)
      naturality := by
        intro n m i
        apply CommRingCat.hom_ext
        apply RingHom.ext
        exact fun a => (eval_transition J i.unop.le p a).symm }

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
