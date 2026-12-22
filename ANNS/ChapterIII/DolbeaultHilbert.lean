module

public import ANNS.ChapterIII.SmoothL2Definite

/-! # ANNS III.2.107. Hilbert completion of compactly supported (p,q)-tests for the actual integral metric -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


/-- Type copy so that no norm is imposed on the original smooth test space. -/
def TestMetric (_g : Fundamental.Metric b) (_h : P.Metric) (p q : ℕ) : Type := Tests P p q

instance : AddCommGroup (TestMetric g h p q) := inferInstanceAs (AddCommGroup (Tests P p q))
instance : Module ℂ (TestMetric g h p q) := inferInstanceAs (Module ℂ (Tests P p q))

def toMetric (p q : ℕ) : Tests P p q ≃ₗ[ℂ] TestMetric g h p q := LinearEquiv.refl ℂ _

/-- Mathlib is linear in the second slot, so here the arguments of the ANNS pairing are reversed. -/
instance testCore : InnerProductSpace.Core ℂ (TestMetric g h p q) where
  inner u v := l2 g h ((toMetric g h p q).symm v).val ((toMetric g h p q).symm u).val
  conj_inner_symm u v := (l2_symm g h _ _).symm
  re_inner_nonneg u := l2_nonneg g h _
  add_left u v w := l2_add_right g h (test_compact ((toMetric g h p q).symm w)) _ _
  smul_left u v c := l2_smul_right g h _ _ _
  definite u he := by
    let f := (toMetric g h p q).symm
    have hz := l2_definite g h (test_compact (f u)) he
    exact f.injective ((show f u = 0 from Subtype.ext hz).trans (map_zero f).symm)

instance : NormedAddCommGroup (TestMetric g h p q) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (TestMetric g h p q) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (TestMetric g h p q))

abbrev L2Forms (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) :=
  UniformSpace.Completion (TestMetric g h p q)

def embed (p q : ℕ) : Tests P p q →ₗ[ℂ] L2Forms g h p q :=
  (UniformSpace.Completion.toComplₗᵢ : TestMetric g h p q →ₗᵢ[ℂ] L2Forms g h p q).toLinearMap.comp
    (toMetric g h p q).toLinearMap

theorem embed_inner (u v : Tests P p q) :
    ⟪embed g h p q u,embed g h p q v⟫_ℂ = l2 g h v.val u.val :=
  UniformSpace.Completion.inner_coe _ _

theorem embed_injective (p q : ℕ) : Injective (embed g h p q) :=
  (UniformSpace.Completion.coe_injective (TestMetric g h p q)).comp (toMetric g h p q).injective

theorem embed_dense (p q : ℕ) : DenseRange (embed g h p q) :=
  UniformSpace.Completion.denseRange_coe.comp (toMetric g h p q).surjective.denseRange
    (UniformSpace.Completion.continuous_coe (TestMetric g h p q))

theorem embed_norm_sq (u : Tests P p q) :
    ‖embed g h p q u‖ ^ 2 = l2Norm g h u.val ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner,l2_self]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
