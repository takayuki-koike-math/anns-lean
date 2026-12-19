module

public import ANNS.ChapterIII.UniformDolbeaultEstimate

/-! # ANNS III.2.107. Intrinsic pointwise Hilbert fibres of fixed bidegree -/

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

/-- A test form equipped with its seminorm at a single point. -/
def AtPoint (_g : Fundamental.Metric b) (_h : P.Metric) (p q : ℕ) (_x : X) : Type := Tests P p q

instance : AddCommGroup (AtPoint g h p q x) := inferInstanceAs (AddCommGroup (Tests P p q))
instance : Module ℂ (AtPoint g h p q x) := inferInstanceAs (Module ℂ (Tests P p q))

def toPoint (p q : ℕ) (x : X) : Tests P p q ≃ₗ[ℂ] AtPoint g h p q x := LinearEquiv.refl ℂ _

instance pointCore : PreInnerProductSpace.Core ℂ (AtPoint g h p q x) where
  inner u v := point g h ((toPoint g h p q x).symm v).val ((toPoint g h p q x).symm u).val x
  conj_inner_symm _ _ := (point_symm g h _ _ x).symm
  re_inner_nonneg _ := (Complex.nonneg_iff.mp (point_ge g h _ x)).1
  add_left _ _ _ := point_add' g h _ _ _ x
  smul_left _ _ _ := point_smul' g h _ _ _ x

instance : SeminormedAddCommGroup (AtPoint g h p q x) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (AtPoint g h p q x) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (AtPoint g h p q x))

/-- Values are identified exactly modulo the nullspace of the pointwise seminorm. -/
abbrev Fibre (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) (x : X) :=
  UniformSpace.Completion (AtPoint g h p q x)

def atFibre (p q : ℕ) (x : X) : Tests P p q →ₗ[ℂ] Fibre g h p q x :=
  (UniformSpace.Completion.toComplₗᵢ : AtPoint g h p q x →ₗᵢ[ℂ] Fibre g h p q x).toLinearMap.comp
    (toPoint g h p q x).toLinearMap

theorem atFibre_inner (u v : Tests P p q) (x : X) :
    ⟪atFibre g h p q x u,atFibre g h p q x v⟫_ℂ = point g h v.val u.val x :=
  UniformSpace.Completion.inner_coe _ _

theorem atFibre_dense (p q : ℕ) (x : X) : DenseRange (atFibre g h p q x) :=
  UniformSpace.Completion.denseRange_coe.comp (toPoint g h p q x).surjective.denseRange
    (UniformSpace.Completion.continuous_coe (AtPoint g h p q x))

theorem atFibre_norm_sq (u : Tests P p q) (x : X) :
    ‖atFibre g h p q x u‖ ^ 2 = (point g h u.val u.val x).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),atFibre_inner]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
