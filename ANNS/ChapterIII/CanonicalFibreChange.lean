module

public import ANNS.ChapterIII.AtFibreCoordinates
public import ANNS.ChapterIII.CommonQuotient
public import ANNS.ChapterIII.TopNormComparison
public import ANNS.ChapterIII.TangentCurvature

/-! # ANNS III.2.110. The metric-independent coefficients of a pointwise fibre element -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

theorem equal_fibre_kernels (p q : ℕ) (x : X) :
    (atFibre g h p q x).ker = (atFibre g' h p q x).ker := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have he := (atFibre_ker g h p q a z).trans (atFibre_ker g' h p q a z).symm
  rwa [show a.val.e.symm z = x from a.val.e.left_inv (a.val.source ha)] at he

theorem exists_changeFibre (p q : ℕ) (x : X) :
    ∃ T : Fibre g h p q x →ₗ[ℂ] Fibre g' h p q x,
      ∀ v,T (atFibre g h p q x v) = atFibre g' h p q x v :=
  L2Existence.exists_quotientMap (E := Tests P p q) (F := Fibre g h p q x)
    (Z := Fibre g' h p q x) (atFibre g h p q x) (atFibre g' h p q x)
    (atFibre_onto g h p q x) (equal_fibre_kernels g h g' p q x).le

def changeFibre (p q : ℕ) (x : X) :
    Fibre g h p q x →ₗ[ℂ] Fibre g' h p q x :=
  (exists_changeFibre g h g' p q x).choose

theorem changeFibre_apply (v : Tests P p q) (x : X) :
    changeFibre g h g' p q x (atFibre g h p q x v) = atFibre g' h p q x v := by
  unfold changeFibre
  exact (exists_changeFibre g h g' p q x).choose_spec v

theorem changeFibre_trans (g'' : Fundamental.Metric b) (x : X) (v : Fibre g h p q x) :
    changeFibre g' h g'' p q x (changeFibre g h g' p q x v) =
      changeFibre g h g'' p q x v := by
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q x v
  rw [changeFibre_apply,changeFibre_apply,changeFibre_apply]

def fibreEquiv (p q : ℕ) (x : X) : Fibre g h p q x ≃ₗ[ℂ] Fibre g' h p q x :=
  L2Existence.quotientEquiv (E := Tests P p q) (F := Fibre g h p q x) (Z := Fibre g' h p q x)
    (atFibre g h p q x) (atFibre g' h p q x)
    (atFibre_onto g h p q x) (atFibre_onto g' h p q x) (equal_fibre_kernels g h g' p q x)

theorem atFibre_eq_iff (v w : Tests P p q) (a : P.Inside ⊤) (z : a.val.domain) :
    atFibre g h p q (a.val.e.symm z) v = atFibre g h p q (a.val.e.symm z) w ↔
    values v.val a z = values w.val a z := by
  rw [← sub_eq_zero,← map_sub,atFibre_vanish g h (v-w) a z]
  change readAt p q a z (v-w) = 0 ↔ _
  rw [(readAt p q a z).map_sub v w,sub_eq_zero]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
