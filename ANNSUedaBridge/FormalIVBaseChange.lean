module

public import ANNSUedaBridge.FormalIVDirectIso
public import ANNSUedaBridge.FormalIVDirectPresentation

/-! # ANNS IV.2.16. Criterion for a morphism to induce an isomorphism after restriction to a finite stage -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

variable {E : Sh (stage R n)}

abbrev onQuotient (f : M ⟶ extension R n E) : onStage M n ⟶ E :=
  (Modules.homEquiv (thick (ideal R) n).ambient M E).symm f

theorem onQuotient_unit (f : M ⟶ extension R n E) :
    toStage M n ≫ (Modules.direct (thick (ideal R) n).ambient).map (onQuotient f) = f :=
  (Modules.homEquiv (thick (ideal R) n).ambient M E).apply_symm_apply f

def QuotientMap (n : ℕ) (f : M ⟶ N) : Prop :=
  Epi f ∧ ∀ (x : R.space) (z : At M x),
    atMap f x z = 0 ↔ z ∈ part ((ideal R).atPoint x) (At M x) n

theorem quotient_of_iso (f : M ⟶ extension R n E) (k : IsIso (onQuotient f)) :
    QuotientMap n f := by
  let g := (Modules.direct (thick (ideal R) n).ambient).map (onQuotient f)
  have a : IsIso g := by unfold g; infer_instance
  have e : f = toStage M n ≫ g := (onQuotient_unit f).symm
  rw [e]
  refine ⟨inferInstance,fun x z => ?_⟩
  change TensorStalk.pointMap (X := R.space.toRingedSpace) x (toStage M n ≫ g) z = 0 ↔ _
  rw [TensorStalk.pointMap_comp]
  change atMap g x (atMap (toStage M n) x z) = 0 ↔ _
  rw [← map_zero (atMap g x), (at_injective g x).eq_iff]
  exact toStage_zero M n x z

theorem iso_of_quotient (f : M ⟶ extension R n E) (k : QuotientMap n f) :
    IsIso (onQuotient f) := by
  have := k.1
  let e : level M n ≅ extension R n E :=
    Constraint.quotientIso (Powers.condition (ideal R) M n) f k.2
  have w : projection M n ≫ e.hom = f :=
    Constraint.quotientIso_hom (Powers.condition (ideal R) M n) f k.2
  have eq : (Modules.direct (thick (ideal R) n).ambient).map (onQuotient f) =
      (stageIso M n).inv ≫ e.hom := by
    apply (cancel_epi (toStage M n)).mp
    rw [onQuotient_unit,← Category.assoc,stageIso_inv,w]
  have : IsIso ((Modules.direct (thick (ideal R) n).ambient).map (onQuotient f)) := by
    rw [eq]
    infer_instance
  exact push_reflects (thick (ideal R) n) (onQuotient f)

theorem onQuotient_iff (f : M ⟶ extension R n E) :
    IsIso (onQuotient f) ↔ QuotientMap n f :=
  ⟨quotient_of_iso f,iso_of_quotient f⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
