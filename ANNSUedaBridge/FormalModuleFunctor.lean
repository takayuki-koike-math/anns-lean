module

public import ANNSUedaBridge.FormalModuleMorphism

/-! # ANNS IV.2.19. Functoriality and zero morphisms -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

theorem morphism_ext {f g : sheaf J M ⟶ sheaf J N}
    (e : ∀ (U : Opens J.base) (s : Vectors J M U),
      f.val.app (op U) s = g.val.app (op U) s) : f = g := by
  apply SheafOfModules.hom_ext
  ext U s
  exact e U.unop s

theorem morphism_id (J : DefiningIdeal R) (M : Sh R) : morphism J (𝟙 M) = 𝟙 (sheaf J M) :=
  morphism_ext fun _ s => onVectors_id s

theorem morphism_comp (J : DefiningIdeal R) (f : M ⟶ N) (g : N ⟶ P) :
    morphism J (f ≫ g) = morphism J f ≫ morphism J g :=
  morphism_ext fun _ s => onVectors_comp f g s

theorem morphism_zero (J : DefiningIdeal R) : morphism J (0 : M ⟶ N) = 0 :=
  morphism_ext fun _ s => onVectors_zero s

/-- Completion along J. Defined on all sheaves of modules, with
exactness asserted only for coherent terms. -/
def completion (J : DefiningIdeal R) : Sh R ⥤ Sh (object J) where
  obj := sheaf J
  map := morphism J
  map_id := morphism_id J
  map_comp := morphism_comp J

instance (J : DefiningIdeal R) : (completion J).PreservesZeroMorphisms where
  map_zero _ _ := morphism_zero J

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
