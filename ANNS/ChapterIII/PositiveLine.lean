module

public import ANNS.ChapterIII.PositiveOverlap
public import ANNS.ChapterIII.LineClosed

/-! # ANNS III.2.26. An intrinsic test for positivity of the actual Chern curvature -/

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

def iCurvature (x : X) : Alg a.dim :=
  evaluate a.domain (a.e x) (Complex.I • h.lineTheta a)

theorem iCurvature_eq (hx : x ∈ a.base) :
    h.iCurvature a x = (2 * (Real.pi : ℂ)) • realAt (h.chernReal ⊤) a x := by
  rw [real_read _ _ le_top hx]
  change _ = (2 * (Real.pi : ℂ)) • evaluate a.domain (a.e x)
    ((Complex.I / (2 * (Real.pi : ℂ))) • h.lineTheta a)
  have hn : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  rw [iCurvature,map_smul,map_smul,smul_smul,mul_div_cancel₀ _ hn]

def IsPositive : Prop :=
  ∀ (a : L.Display) x, x ∈ a.base → Fundamental.Positive (h.iCurvature a x)

theorem positive_of_cover (hc : ∀ x, ∃ a : L.Display, x ∈ a.base ∧
    Fundamental.Positive (h.iCurvature a x)) : h.IsPositive := by
  intro a x ha
  obtain ⟨b,hb,hp⟩ := hc x
  rw [h.iCurvature_eq b hb] at hp
  rw [h.iCurvature_eq a ha]
  exact positive_overlap _ _ _ ha hb trivial _ hp

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
