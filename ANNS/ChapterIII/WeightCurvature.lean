module

public import ANNS.ChapterIII.LineHessian
public import ANNS.ChapterIII.StrictHessian
public import ANNS.ChapterIII.StrictAtlas
public import ANNS.ChapterIII.WeakPositive

/-! # ANNS III.2.104. The curvature convention (149) and plurisubharmonic weights (p.458) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

open Plurisubharmonic Strict

open Hypersurface Levi

theorem psh_coordinates :
    A.PshOn (Plane.ofReal (h.weight a)) a.base ↔
      Psh a.domain (Plane.ofReal (h.weight a ∘ a.e.symm)) := by
  refine ⟨fun hp ↦ psh_coords a.admitted hp,fun hp y hy ↦ ?_⟩
  exact (psh_iff a.admitted (a.source hy)).mpr
    ⟨_,a.domain.isOpen,a.to_domain hy,hp⟩

theorem strict_coordinates :
    A.StrictPshOn (Plane.ofReal (h.weight a)) a.base ↔
      StrictOn a.domain (Plane.ofReal (h.weight a ∘ a.e.symm)) := by
  refine ⟨fun hp ↦ strict_coords a.admitted hp,fun hp y hy ↦ ?_⟩
  exact (strict_chart_iff a.admitted (a.source hy)).mpr (hp _ (a.to_domain hy))

def SemipositiveCurvature : Prop :=
  ∀ z ∈ a.domain,SemipositiveAt (a.dim-1) (evaluate a.domain z (Complex.I • h.lineTheta a))

def PositiveCurvature : Prop :=
  ∀ z ∈ a.domain,Fundamental.Positive (evaluate a.domain z (Complex.I • h.lineTheta a))

theorem matrix_test {M : OneOne.Mat n} (hM : M.IsHermitian) :
    SemipositiveAt (n-1) (ppForm OneOne.singleRow M) ↔ M.PosSemidef := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hM,fun v ↦ ?_⟩,?_⟩
    · simp [dotProduct]
    · exact fun _ _ ↦ ⟨0,le_rfl,by simp [ppForm]⟩
  | succ d => exact Bidegree.lemma_1_7_iii (by omega) hM

theorem psh_iff_curvature :
    A.PshOn (Plane.ofReal (h.weight a)) a.base ↔ h.SemipositiveCurvature a := by
  have hf : ContDiffOn ℝ 2 (h.weight a ∘ a.e.symm) a.domain :=
    (h.smooth_weight a).of_le (by simp)
  rw [psh_coordinates,proposition_2_81 a.domain.isOpen hf,SemipositiveCurvature]
  refine forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
  rw [h.curvature_of_weight a hz (h.weight a ∘ a.e.symm) EventuallyEq.rfl]
  exact (matrix_test (Plurisubharmonic.hermitian (hf.contDiffAt (a.domain.isOpen.mem_nhds hz)))).symm

theorem strict_iff_curvature :
    A.StrictPshOn (Plane.ofReal (h.weight a)) a.base ↔ h.PositiveCurvature a := by
  have hf : ContDiffOn ℝ 2 (h.weight a ∘ a.e.symm) a.domain :=
    (h.smooth_weight a).of_le (by simp)
  rw [strict_coordinates,strict_form a.domain.isOpen hf,PositiveCurvature]
  refine forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
  rw [h.curvature_of_weight a hz (h.weight a ∘ a.e.symm) EventuallyEq.rfl]
  rfl

end Metric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
