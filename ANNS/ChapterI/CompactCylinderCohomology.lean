module

public import ANNS.ChapterI.CompactCylinderLinearMaps

/-! # Fiber integration and Thom maps on compactly supported de Rham quotients

The maps are induced from actual complex-linear test-form operators. The
degree-zero boundary case is proved separately by the fundamental theorem
of calculus. No abstract chain equivalence is supplied as an assumption.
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

def integrateCycles : cycles (F := F) (cylinder U) (p+1) →ₗ[ℂ] cycles (F := F) U p where
  toFun η := ⟨integrate U η.val,by
    have h := integrate_d_add_d_integrate U η.val
    have hz : testD (ℝ × E) F (p+1) (cylinder U) η.val=0 := η.property
    rw [hz,show integrate (p := p+1) U (0 : Tests (ℝ × E) F (p+2) (cylinder U))=0 from
      (integrateLM (p := p+1) U).map_zero,zero_add] at h
    exact h⟩
  map_add' η ζ := Subtype.ext ((integrateLM U).map_add η.val ζ.val)
  map_smul' c η := Subtype.ext ((integrateLM U).map_smul c η.val)

def thomCycles (θ : TestFunction interval ℝ ⊤) : cycles (F := F) U p →ₗ[ℂ]
    cycles (F := F) (cylinder U) (p+1) where
  toFun η := ⟨thom U θ η.val,by
    change testD (ℝ × E) F (p+1) (cylinder U) (thom U θ η.val)=0
    rw [d_thom,show testD E F p U η.val=0 from η.property,
      show thom (p := p+1) U θ (0 : Tests E F (p+1) U)=0 from (thomLM U θ).map_zero,neg_zero]⟩
  map_add' η ζ := Subtype.ext ((thomLM U θ).map_add η.val ζ.val)
  map_smul' c η := Subtype.ext ((thomLM U θ).map_smul c η.val)

theorem integrate_boundaries : boundaries (F := F) (cylinder U) (p+1) ≤
    (boundaries (F := F) U p).comap (integrateCycles U p) := by
  rintro _ ⟨ζ,rfl⟩
  cases p with
  | zero =>
    change integrateCycles U 0 (boundary (cylinder U) 0 ζ) ∈ (⊥ : Submodule ℂ (cycles (F := F) U 0))
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact integrate_d_zero U ζ
  | succ p =>
    refine ⟨-integrate U ζ,?_⟩
    apply Subtype.ext
    change testD E F p U (-integrate U ζ)=integrate U (testD (ℝ × E) F (p+1) (cylinder U) ζ)
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (integrate_d_add_d_integrate U ζ)).symm

omit [CompleteSpace F] in
theorem thom_boundaries (θ : TestFunction interval ℝ ⊤) : boundaries (F := F) U p ≤
    (boundaries (F := F) (cylinder U) (p+1)).comap (thomCycles U p θ) := by
  intro η hη
  cases p with
  | zero =>
    have hz : η=0 := hη
    rw [hz]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨ζ,rfl⟩ := hη
    refine ⟨-thom U θ ζ,?_⟩
    apply Subtype.ext
    change testD (ℝ × E) F (p+1) (cylinder U) (-thom U θ ζ)=thom U θ (testD E F p U ζ)
    rw [map_neg,d_thom,neg_neg]

def integrateCohomology : Cohomology (F := F) (cylinder U) (p+1) →ₗ[ℂ] Cohomology (F := F) U p :=
  (boundaries (F := F) (cylinder U) (p+1)).mapQ (boundaries (F := F) U p)
    (integrateCycles U p) (integrate_boundaries U p)

def thomCohomology (θ : TestFunction interval ℝ ⊤) : Cohomology (F := F) U p →ₗ[ℂ]
    Cohomology (F := F) (cylinder U) (p+1) :=
  (boundaries (F := F) U p).mapQ (boundaries (F := F) (cylinder U) (p+1))
    (thomCycles U p θ) (thom_boundaries U p θ)

theorem integrateCohomology_classOf (η : cycles (F := F) (cylinder U) (p+1)) :
    integrateCohomology U p (classOf (cylinder U) (p+1) η)=classOf U p (integrateCycles U p η) := rfl

omit [CompleteSpace F] in
theorem thomCohomology_classOf (θ : TestFunction interval ℝ ⊤) (η : cycles (F := F) U p) :
    thomCohomology U p θ (classOf U p η)=classOf (cylinder U) (p+1) (thomCycles U p θ η) := rfl

end ANNS.CompactCylinder
