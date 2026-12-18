module

public import Oka.NormalizeDirectAlgebra
public import Oka.NormalizeModificationImage
public import Oka.NormalizeCanonical

/-! The normalization algebra on the stalk of a proper modification with normal source. -/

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
variable (h : IsModification u) (n : Normal B)

namespace IsModification

/-- The comparison between direct images respects the original structure map. -/
def imageAlgebraEquiv (p : X) :
    imageStalk A p ≃ₐ[baseStalk A p] directStalk u p :=
  AlgEquiv.ofRingEquiv (f := atRingIso (h.ringImage n) p) (by
    intro r
    change atRingStalk (h.ringImage n).hom p (atRingStalk (projectionMap A).ringMap p r) =
      atRingStalk u.ringMap p r
    rw [atRingStalk_comp,h.ringImage_comm n])

def integral (p : X) :
    directStalk u p ≃ₐ[baseStalk A p] Closure (baseStalk A p) :=
  (h.imageAlgebraEquiv n p).symm.trans (integralEquiv h.target p)

theorem integral_unique (e : directStalk u p ≃ₐ[baseStalk A p] Closure (baseStalk A p)) :
    e = h.integral n p := by
  have i := Normalize.integral_unique h.target ((h.imageAlgebraEquiv n p).trans e)
  apply AlgEquiv.ext
  intro x
  obtain ⟨r,rfl⟩ := (h.imageAlgebraEquiv n p).surjective x
  simpa only [integral,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply] using DFunLike.congr_fun i r

include h n in
theorem finite_algebra (p : X) : Module.Finite (baseStalk A p) (directStalk u p) := by
  have := finite_stalk h.target p
  exact Module.Finite.of_surjective (h.imageAlgebraEquiv n p).toLinearEquiv.toLinearMap
    (h.imageAlgebraEquiv n p).surjective

end IsModification
end Oka.Grauert.Normalize
