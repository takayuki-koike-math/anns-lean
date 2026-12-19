module

public import ANNS.ChapterIII.DolbeaultGrothendieckCurrents
public import ANNS.ChapterIII.SmoothCurrentCoordinateChange

/-! # ANNS III.2.114. The inclusion of bundle-valued forms in currents on any open set -/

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

open Plurisubharmonic.PotentialCurrent

namespace Display

variable (a b : P.Display)

theorem asCurrent_pull (h : a.base ≤ b.base) (u : Local b.domain) :
    a.pullDistribution b h (asCurrent b.domain u) =
      asCurrent a.domain ((a.substitution b h).pullForm u) := by
  rw [pullDistribution,LinearMap.comp_apply,asCurrent_res,transport_smooth]
  apply congrArg (asCurrent _)
  apply Bidegree.evaluate_ext
  intro z hz
  rw [Substitution.pullForm_apply _ _ hz,Substitution.pullForm_apply _ _ hz]
  exact congrArg (Bidegree.back (Jacobian.hol (a.coords b) z))
    (evaluate_restrict (b.cut_domain_le a.base) u ((a.overlap b h).map hz))

theorem asCurrent_transform (h : a.base ≤ b.base) (u : Column b.domain r) (i : Fin r) :
    asCurrent a.domain (a.transform b h u i) =
      a.transformCurrent b h (fun j ↦ asCurrent b.domain (u j)) i := by
  rw [transform,act_apply,transformCurrent_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [a.asCurrent_pull b h,asCurrent_times]

end Display

variable (P)

def embedForm (U : Opens X) (p q : ℕ) : P.Form U p q →ₗ[ℂ] P.CurrentForm U p q where
  toFun v := by
    refine ⟨fun a i ↦ asCurrent a.val.domain (v.val a i),?_,?_⟩
    · intro a b ha hb h
      funext i
      change asCurrent a.domain (v.val ⟨a,ha⟩ i) = _
      rw [Form.change v a b ha hb h,a.asCurrent_transform]
    exact fun a ha i ↦ asCurrent_type (v.degree a ha i)
  map_add' v w := CurrentForm.ext fun a h i ↦
    map_add (asCurrent a.domain) (v.val ⟨a,h⟩ i) (w.val ⟨a,h⟩ i)
  map_smul' z v := CurrentForm.ext fun a h i ↦ map_smul (asCurrent a.domain) z (v.val ⟨a,h⟩ i)

theorem embedForm_apply (v : P.Form U p q) (a : P.Display) (ha : a.base ≤ U) (i : Fin r) :
    (P.embedForm U p q v).val ⟨a,ha⟩ i = asCurrent a.domain (v.val ⟨a,ha⟩ i) := rfl

theorem embedForm_injective (U : Opens X) (p q : ℕ) : Injective (P.embedForm U p q) :=
  fun _ _ h ↦ Form.ext fun a ha i ↦ asCurrent_injective _ (congrArg
    (fun v : P.CurrentForm U p q ↦ v.val ⟨a,ha⟩ i) h)

theorem embedForm_restrict (h : T ≤ U) (v : P.Form U p q) :
    P.restrictCurrent p q h (P.embedForm U p q v) = P.embedForm T p q (P.restrictForm p q h v) :=
  rfl

theorem embedForm_dbar (v : P.Form U p q) :
    P.currentDbar U p q (P.embedForm U p q v) = P.embedForm U p (q+1) (P.dbar U p q v) :=
  CurrentForm.ext fun a ha i ↦ asCurrent_derivative .anti (v.val ⟨a,ha⟩ i)

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
