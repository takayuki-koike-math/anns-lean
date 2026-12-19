module

public import ANNS.ChapterIII.LineMetricPointNorm

/-! # ANNS III.2.113. The identity on the underlying bundle coefficients and exact norm scaling -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096
theorem line_fibre_kernels (p q : ℕ) (x : X) :
    (atFibre g h p q x).ker = (atFibre g k p q x).ker := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have he := (atFibre_ker g h p q a z).trans (atFibre_ker g k p q a z).symm
  rwa [show a.val.e.symm z = x from a.val.e.left_inv (a.val.source ha)] at he

theorem exists_lineFibre (p q : ℕ) (x : X) :
    ∃ T : Fibre g h p q x →ₗ[ℂ] Fibre g k p q x,
      ∀ v,T (atFibre g h p q x v) = atFibre g k p q x v :=
  L2Existence.exists_quotientMap (E := Tests P p q) (F := Fibre g h p q x)
    (Z := Fibre g k p q x) (atFibre g h p q x) (atFibre g k p q x)
    (atFibre_onto g h p q x) (line_fibre_kernels g h k p q x).le

def lineFibre (p q : ℕ) (x : X) :
    Fibre g h p q x →ₗ[ℂ] Fibre g k p q x :=
  (exists_lineFibre g h k p q x).choose

theorem lineFibre_apply (v : Tests P p q) (x : X) :
    lineFibre g h k p q x (atFibre g h p q x v) = atFibre g k p q x v := by
  unfold lineFibre
  exact (exists_lineFibre g h k p q x).choose_spec v

theorem lineFibre_trans (x : X) (v : Fibre g h p q x) :
    lineFibre g k l p q x (lineFibre g h k p q x v) =
      lineFibre g h l p q x v := by
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q x v
  rw [lineFibre_apply,lineFibre_apply,lineFibre_apply]


theorem lineFibre_inner (x : X) (u v : Fibre g h p q x) :
    ⟪lineFibre g h k p q x u,lineFibre g h k p q x v⟫_ℂ =
      (h.ratio k x : ℂ) * ⟪u,v⟫_ℂ := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h p q x u
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q x v
  rw [lineFibre_apply,lineFibre_apply,atFibre_inner,atFibre_inner,point_scale g h k]

theorem lineFibre_norm (x : X) (v : Fibre g h p q x) :
    ‖lineFibre g h k p q x v‖ ^ 2 = h.ratio k x * ‖v‖ ^ 2 := by
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q x v
  rw [lineFibre_apply,atFibre_norm_sq,atFibre_norm_sq,point_scale_re g h k]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
