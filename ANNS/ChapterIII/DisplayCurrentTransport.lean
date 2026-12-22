module

public import ANNS.ChapterIII.CurrentOverlap
public import ANNS.ChapterIII.DolbeaultGrothendieckSmooth

/-! # ANNS III.2.114. Pullback of a local current into a smaller display -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

theorem overlap (h : a.base ≤ b.base) :
    Biholomorphic (a.coords b) (b.coords a) a.domain ((b.cut a.base).domain : Set (H (b.cut a.base).dim)) := by
  have e : a.base ≤ (b.cut a.base).base := le_inf h le_rfl
  refine ⟨a.domain.isOpen,(b.cut a.base).domain.isOpen,
    (a.substitution (b.cut a.base) e).1,
    ((b.cut a.base).substitution a (b.cut_in a.base)).1,
    (a.substitution (b.cut a.base) e).2,
    ((b.cut a.base).substitution a (b.cut_in a.base)).2,?_,?_⟩
  · intro z hz
    rw [coords,coords,Function.comp_apply,Function.comp_apply,
      b.e.left_inv (b.source (h (a.from_domain hz))),a.e.right_inv hz.1]
  intro w hw
  change b.e (a.e.symm (a.e (b.e.symm w))) = w
  have hz : b.e.symm w ∈ a.base := hw.2.2
  rw [a.e.left_inv (a.source hz),b.e.right_inv hw.1]

def pullDistribution (h : a.base ≤ b.base) :
    Field (Current b.domain) b.dim →ₗ[ℂ] Field (Current a.domain) a.dim :=
  (LocalDolbeault.transport (a.overlap b h)).comp (restrict (b.cut_domain_le a.base))

theorem pullDistribution_type (h : a.base ≤ b.base) {S : Field (Current b.domain) b.dim}
    (hs : S ∈ forms (Current b.domain) b.dim p q) :
    a.pullDistribution b h S ∈ forms (Current a.domain) a.dim p q :=
  transport_type (a.overlap b h) (map_coefficients (restrictScalar (b.cut_domain_le a.base)) hs)

theorem pullDistribution_dbar (h : a.base ≤ b.base) (S : Field (Current b.domain) b.dim) :
    a.pullDistribution b h (onCurrents b.domain .anti S) =
      onCurrents a.domain .anti (a.pullDistribution b h S) := by
  rw [pullDistribution,LinearMap.comp_apply,LinearMap.comp_apply,restriction_commutes,
    transport_commutes]

def send (h : a.base ≤ b.base) (i j : Fin r) :
    Field (Test a.domain) a.dim →ₗ[ℂ] Field (Test b.domain) b.dim :=
  (push (b.cut_domain_le a.base)).comp
    ((pullTest (a.overlap b h).symm).comp (testField (a.entries b h i j)))

theorem send_action (h : a.base ≤ b.base) (i j : Fin r)
    (S : Field (Current b.domain) b.dim) (η : Field (Test a.domain) a.dim) :
    action a.domain (currentField (a.entries b h i j) (a.pullDistribution b h S)) η =
      action b.domain S (a.send b h i j η) := by
  rw [action_currentField,pullDistribution,LinearMap.comp_apply,transport_action,restrict_action]
  rfl

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
