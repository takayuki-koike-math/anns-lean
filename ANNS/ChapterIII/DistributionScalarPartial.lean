module

public import ANNS.ChapterIII.DistributionScalarConjugation
public import ANNS.ChapterIII.RealOneOnePotential

/-! # ANNS III.2.118. The two differentials on distribution forms and their exactness equations -/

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

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Distribution

variable (a : (line A).Display)

/-- Holomorphic differential in the canonical smooth frame, on any open set. -/
def hol : Sections A U p q →ₗ[ℂ] Sections A U (p+1) q where
  toFun v := bar (anti (bar v))
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smulₛₗ,starRingEnd_self_apply,RingHom.id_apply]

theorem hol_bar (v : Sections A U p q) : hol (bar v) = bar (anti v) := by
  change bar (anti (bar (bar v))) = _
  rw [involution]

theorem anti_bar (v : Sections A U p q) : anti (bar v) = bar (hol v) :=
  (involution (anti (bar v))).symm

theorem coeff_hol (ha : a.base ≤ U) (v : Sections A U p q) :
    coeff a ha (hol v) = onCurrents a.domain .hol (coeff a ha v) := by
  rw [show hol v = bar (anti (bar v)) from rfl,coeff_bar,coeff_anti,coeff_bar]
  change barField _ (derivative (currentDirection a.domain) .anti _) = _
  rw [barField_derivative (barCurrent_direction a.domain)]
  change onCurrents a.domain .hol (barField _ (barField _ _)) = _
  rw [show barField (barCurrent a.domain) (barField (barCurrent a.domain) (coeff a ha v)) =
      coeff a ha v from current_twice _]

theorem cross (v : Sections A U p q) : hol (anti v) + anti (hol v) = 0 := by
  apply coeff_ext
  intro a ha
  rw [map_add,coeff_hol,coeff_anti,coeff_anti,coeff_hol,map_zero]
  exact (double_complex (current_comm a.domain) (coeff a ha v)).2.2

def hessian : Sections A U p q →ₗ[ℂ] Sections A U (p+1) (q+1) := hol.comp anti

theorem hessian_bar (v : Sections A U p q) : bar (hessian v) = - hessian (bar v) := by
  change bar (hol (anti v)) = -hol (anti (bar v))
  rw [← anti_bar,← hol_bar]
  exact eq_neg_of_add_eq_zero_right (cross (bar v))

/-- Exactness for d. The total differential acts on the sum of the components,
with no assumption on either of its pure-type components. -/
def Exact (w : Sections A U 1 1) : Prop :=
  ∃ (u : Sections A U 1 0) (v : Sections A U 0 1), ∀ a ha,
    coeff a ha w = Bidegree.d (currentDirection a.domain) (coeff a ha u + coeff a ha v)

theorem exact_iff (w : Sections A U 1 1) :
    Exact w ↔ ∃ (u : Sections A U 1 0) (v : Sections A U 0 1),
      hol u = 0 ∧ anti v = 0 ∧ w = anti u + hol v := by
  constructor
  · rintro ⟨u,v,e⟩
    have H (a : (line A).Display) (ha : a.base ≤ U) :=
      (split_exact _ (typed a ha u) (typed a ha v) (typed a ha w)).mp (e a ha)
    refine ⟨u,v,coeff_ext fun a ha ↦ ?_,coeff_ext fun a ha ↦ ?_,coeff_ext fun a ha ↦ ?_⟩
    · rw [coeff_hol,map_zero]
      exact (H a ha).1
    · rw [coeff_anti,map_zero]
      exact (H a ha).2.1
    rw [map_add,coeff_anti,coeff_hol]
    exact (H a ha).2.2
  rintro ⟨u,v,h,k,e⟩
  refine ⟨u,v,fun a ha ↦ (split_exact _ (typed a ha u) (typed a ha v) (typed a ha w)).mpr ?_⟩
  change onCurrents _ .hol _ = 0 ∧ onCurrents _ .anti _ = 0 ∧
    coeff a ha w = onCurrents _ .anti _ + onCurrents _ .hol _
  rw [← coeff_hol,← coeff_anti,← coeff_anti,← coeff_hol,h,k,e,map_zero,map_zero,map_add]
  exact ⟨rfl,rfl,rfl⟩

end Distribution

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
