module

public import ANNSUedaBridge.FormalModuleSections
public import ANNSUedaBridge.FormalModuleInduced

/-! # ANNS IV.2.19. A morphism of sheaves acts on compatible vector jets -/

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

abbrev onValue (J : DefiningIdeal R) (f : M ⟶ N) (x : R.space) :=
  AdicCompletion.map (J.atPoint x) (atMap f x)

theorem Regular.image (f : M ⟶ N) {s : Family J M U} (h : Regular J M s) :
    Regular J N (U := U) (fun p => onValue J f p.val.val (s p)) := by
  intro p n
  obtain ⟨B,t,b,d⟩ := h p n
  refine ⟨B,f.val.app (op B) t,b,?_⟩
  filter_upwards [d] with y u
  intro i j
  rw [← atGerm_map]
  exact map_rep _ (u i j)

def onVectors (J : DefiningIdeal R) (f : M ⟶ N) (U : Opens C) :
    Vectors J M U →ₗ[Model.Sec J U] Vectors J N U where
  toFun s := ⟨fun p => onValue J f p.val.val (s.val p),Regular.image f s.property⟩
  map_add' s t := sections_ext fun p => map_add (onValue J f p.val.val) (s.val p) (t.val p)
  map_smul' a s := sections_ext fun p =>
    map_smul (onValue J f p.val.val) (coefficient J p a) (s.val p)

theorem value_eq (f : M ⟶ N) (s : Vectors J M U) (p : U) :
    (onVectors J f U s).val p = onValue J f p.val.val (s.val p) := rfl

theorem onVectors_id (s : Vectors J M U) : onVectors J (𝟙 M) U s = s := by
  apply sections_ext
  intro p
  have e : atMap (𝟙 M) p.val.val = LinearMap.id :=
    LinearMap.ext (TensorStalk.pointMap_id (X := R.space.toRingedSpace))
  rw [value_eq,onValue,e,AdicCompletion.map_id]
  rfl

theorem onVectors_comp (f : M ⟶ N) (g : N ⟶ P) (s : Vectors J M U) :
    onVectors J (f ≫ g) U s = onVectors J g U (onVectors J f U s) := by
  apply sections_ext
  intro p
  have e : atMap (f ≫ g) p.val.val = (atMap g p.val.val).comp (atMap f p.val.val) :=
    LinearMap.ext (TensorStalk.pointMap_comp (X := R.space.toRingedSpace) f g)
  rw [value_eq,value_eq,value_eq,onValue,onValue,onValue,e,AdicCompletion.map_comp_apply]

theorem onVectors_zero (s : Vectors J M U) : onVectors J (0 : M ⟶ N) U s = 0 := by
  apply sections_ext
  intro p
  have e : atMap (0 : M ⟶ N) p.val.val = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨B,_,b,t,rfl⟩ := atGerm_exists M
      (show p.val.val ∈ (⊤ : Opens R.space) from trivial) z
    rw [atGerm_map]
    exact map_zero (atGerm N b)
  rw [value_eq,onValue,e,AdicCompletion.map_zero]
  rfl

theorem onVectors_fromOpen (f : M ⟶ N) (i : ∀ p : U,p.val.val ∈ B) (s : Coherence.Sec M B) :
    onVectors J f U (fromOpen J M i s) = fromOpen J N i (f.val.app (op B) s) :=
  sections_ext fun p =>
    congrArg (AdicCompletion.of (J.atPoint p.val.val) (At N p.val.val))
      (atGerm_map f (i p) s)

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
