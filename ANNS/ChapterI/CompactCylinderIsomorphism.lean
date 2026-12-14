module

public import ANNS.ChapterI.CompactCylinderCohomology
public import ANNS.ChapterI.UnitIntervalTestFunction

/-! # I.8.46: the actual compactly supported cylinder cohomology isomorphism

For every open normed-space domain and complete complex coefficient space,
integration is an isomorphism H_c^(p+1)((0,1) times U) to H_c^p(U). The
inverse uses the explicitly constructed normalized bump. Both inverse laws
follow from the concrete compactly supported homotopy already proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open ExteriorDerivative CompactDeRham

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : Opens E) (p : ℕ)

local instance (q : ℕ) : AddCommGroup (cycles (F := F) U q) := (cycles (F := F) U q).addCommGroup
local instance (q : ℕ) : Module ℂ (cycles (F := F) U q) := (cycles (F := F) U q).module
local instance (q : ℕ) : AddCommGroup (cycles (F := F) (cylinder U) q) :=
  (cycles (F := F) (cylinder U) q).addCommGroup
local instance (q : ℕ) : Module ℂ (cycles (F := F) (cylinder U) q) :=
  (cycles (F := F) (cylinder U) q).module

theorem integrate_thom_cohomology (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (c : Cohomology (F := F) U p) :
    integrateCohomology U p (thomCohomology U p θ c)=c := by
  obtain ⟨η,rfl⟩ := classOf_surjective U p c
  rw [thomCohomology_classOf,integrateCohomology_classOf]
  congr 1
  apply Subtype.ext
  exact integrate_thom U θ hθ η.val

theorem thom_integrate_cohomology (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (c : Cohomology (F := F) (cylinder U) (p+1)) :
    thomCohomology U p θ (integrateCohomology U p c)=c := by
  obtain ⟨η,rfl⟩ := classOf_surjective (cylinder U) (p+1) c
  rw [integrateCohomology_classOf,thomCohomology_classOf,classOf_eq_iff]
  refine ⟨-homotopy U θ hθ η.val,?_⟩
  apply Subtype.ext
  change testD (ℝ × E) F p (cylinder U) (-homotopy U θ hθ η.val)=
    thom U θ (integrate U η.val)-η.val
  rw [map_neg,closed_homotopy_primitive U θ hθ η.val η.property,neg_sub]

def cylinderEquiv : Cohomology (F := F) (cylinder U) (p+1) ≃ₗ[ℂ] Cohomology (F := F) U p :=
  { integrateCohomology U p with
    invFun := thomCohomology U p unitKernel
    left_inv := thom_integrate_cohomology U p unitKernel unitKernel_mass
    right_inv := integrate_thom_cohomology U p unitKernel unitKernel_mass }

theorem cylinderEquiv_apply (c : Cohomology (F := F) (cylinder U) (p+1)) :
    cylinderEquiv U p c=integrateCohomology U p c := rfl

theorem cylinderEquiv_symm_apply (c : Cohomology (F := F) U p) :
    (cylinderEquiv U p).symm c=thomCohomology U p unitKernel c := rfl

end ANNS.CompactCylinder
