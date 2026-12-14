module

public import ANNS.ChapterI.CompactCubeCohomology

/-! # An explicit normalized bump representative of the top cube class

The representative is the iterated Thom form made from the actual unit-mass
interval bump. Its exterior derivative is zero and its iterated integral is
the prescribed coefficient. In particular, coefficient one gives a generator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactDeRham CompactCylinder ExteriorDerivative

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def topTest : (n : ℕ) → F → Space (F := F) (domain n) n
  | 0,c => ZeroDimensionalForms.constantTest c
  | n+1,c => thom (domain n) unitKernel (topTest n c)

omit [CompleteSpace F] in
theorem topTest_closed : ∀ (n : ℕ) (c : F), d (domain n) n (topTest F n c)=0
  | 0,c => ZeroDimensionalForms.differential_zero _ _ _
  | n+1,c => by
    change testD (ℝ × Model n) F (n+1) (cylinder (domain n))
      (thom (domain n) unitKernel (topTest F n c))=0
    rw [d_thom]
    have h := topTest_closed n c
    change testD (Model n) F n (domain n) (topTest F n c)=0 at h
    rw [h]
    change -thomLM (domain n) unitKernel (0 : Space (F := F) (domain n) (n+1))=0
    rw [map_zero,neg_zero]

def topCycle (n : ℕ) (c : F) : cycles (F := F) (domain n) n :=
  ⟨topTest F n c,topTest_closed F n c⟩

theorem topEquiv_topCycle : ∀ (n : ℕ) (c : F),
    topEquiv F n (classOf (domain n) n (topCycle F n c))=c
  | 0,c => rfl
  | n+1,c => by
    change topEquiv F n (integrateCohomology (domain n) n
      (classOf (cylinder (domain n)) (n+1) (topCycle F (n+1) c)))=c
    rw [integrateCohomology_classOf]
    have he : integrateCycles (domain n) n (topCycle F (n+1) c)=topCycle F n c := by
      apply Subtype.ext
      exact integrate_thom (domain n) unitKernel unitKernel_mass (topTest F n c)
    rw [he,topEquiv_topCycle n c]

theorem topEquiv_symm (n : ℕ) (c : F) :
    (topEquiv F n).symm c=classOf (domain n) n (topCycle F n c) := by
  apply (topEquiv F n).injective
  rw [LinearEquiv.apply_symm_apply,topEquiv_topCycle]

end ANNS.CompactCube
