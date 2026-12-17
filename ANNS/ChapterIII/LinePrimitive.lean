module

public import ANNS.ChapterIII.RealFunctionForms
public import ANNS.ChapterIII.LineClosed

/-! # ANNS III.2.22. Local weights as actual smooth functions on the frame domain -/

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

def refit (e : c.base ≤ a.base) : L.Display :=
  { c with T := a.T, frame := a.frame, valid := e.trans a.valid }

theorem weight_smooth : L.SmoothReal a.base (h.weight a) :=
  fun c ↦ h.smooth_weight (refit a c.val c.property)

def beta : L.RealForms a.base 1 := (h.weight_smooth a).dC

theorem theta_refit (e : c.base ≤ a.base) :
    h.lineTheta (refit a c e) = h.lineTheta c :=
  (h.lineTheta_change (refit a c e) c le_rfl).trans (h.lineTheta_change c c le_rfl).symm

theorem chern_restrict (e : T ≤ U) :
    L.realRes 2 e (h.chernReal U) = h.chernReal T := rfl

theorem beta_read (c : L.Inside a.base) :
    (h.weight_smooth a).complex.read c = h.φ (refit a c.val c.property) := rfl

theorem beta_d : L.realD a.base 1 (h.beta a) = h.chernReal a.base := by
  apply Subtype.ext
  funext c
  let b := refit a c.val c.property
  change d (direction b.domain) (dc (direction b.domain) (h.localWeight b)) =
    chernScale • h.lineTheta c.val
  exact (h.formula_149 b).symm.trans
    (congrArg (chernScale • ·) (h.theta_refit a c.val c.property))

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
