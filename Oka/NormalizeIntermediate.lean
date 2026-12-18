module

public import Oka.NormalizeNormalizedSource
public import Oka.NormalizeModificationAlgebra
public import Oka.NormalizeDirectInjection

/-! Any modification gives an intermediate algebra inside the finite normalization algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

/-- Pull sections back to the normalized source, and identify its direct
image with the normalization algebra of the base. -/
def inclusion (p : X) : directStalk u p →ₐ[baseStalk A p] imageStalk A p := by
  have := second h.source
  exact (h.normalize_source.imageAlgebraEquiv (normal h.source) p).symm.toAlgHom.comp
    (changeSource u (projectionMap B) p)

theorem inclusion_injective (p : X) : Function.Injective (h.inclusion p) := by
  have := second h.source
  exact (h.normalize_source.imageAlgebraEquiv (normal h.source) p).symm.injective.comp
    (changeSource_injective u (projectionMap B) (Normalize.onto h.source) p)

def intermediate (p : X) : Subalgebra (baseStalk A p) (imageStalk A p) :=
  (h.inclusion p).range

def intermediateEquiv (p : X) :
    directStalk u p ≃ₐ[baseStalk A p] h.intermediate p :=
  AlgEquiv.ofInjective (h.inclusion p) (h.inclusion_injective p)

theorem inclusion_scalar (r : baseStalk A p) :
    h.inclusion p (algebraMap (baseStalk A p) (directStalk u p) r) = scalarAt A p r :=
  (h.inclusion p).commutes r

include h

theorem finite_direct (p : X) : Module.Finite (baseStalk A p) (directStalk u p) := by
  have := StalkRing.reduced_noetherian h.target p
  have := finite_stalk h.target p
  exact Module.Finite.of_injective (h.inclusion p).toLinearMap (h.inclusion_injective p)

theorem integral_direct (p : X) : Algebra.IsIntegral (baseStalk A p) (directStalk u p) := by
  have := h.finite_direct p
  exact Algebra.IsIntegral.of_finite _ _

theorem direct_denominator (p : X) :
    ∃ d ∈ nonZeroDivisors (baseStalk A p), ∀ z : directStalk u p, ∃ b,
      z * algebraMap (baseStalk A p) (directStalk u p) d =
        algebraMap (baseStalk A p) (directStalk u p) b := by
  obtain ⟨d,hd,e⟩ := stalk_denominator h.target p
  refine ⟨d,hd,fun z => ?_⟩
  obtain ⟨b,t⟩ := e (h.inclusion p z)
  exact ⟨b,h.inclusion_injective p (by rw [map_mul,h.inclusion_scalar,h.inclusion_scalar,t])⟩

end IsModification
end Oka.Grauert.Normalize
