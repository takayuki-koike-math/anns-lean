module

public import ANNS.ChapterIII.ExteriorBundle
public import ANNS.ChapterIII.BundleActualAtlas

/-! # ANNS pp.404,409. The action on the top exterior power and the transition determinant. -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Exterior

open exteriorPower

theorem det_scalar (a : H r [⋀^Fin r]→ₗ[ℂ] ℂ) (f : H r →ₗ[ℂ] H r)
    (v : Fin r → H r) : a (f ∘ v) = LinearMap.det f * a v := by
  rw [a.eq_smul_basis_det (Pi.basisFun ℂ (Fin r))]
  simp only [_root_.smul_apply,smul_eq_mul,Module.Basis.det_comp]
  ring

theorem top_action (f : H r →ₗ[ℂ] H r) (u : ⋀[ℂ]^r (H r)) :
    exteriorPower.map r f u = LinearMap.det f • u := by
  have hv : u ∈ Submodule.span ℂ (Set.range (ιMulti ℂ r (M := H r))) := by
    rw [ιMulti_span]
    trivial
  induction hv using Submodule.span_induction with
  | mem w h =>
    obtain ⟨v,rfl⟩ := h
    rw [map_apply_ιMulti]
    apply (pack r r).injective
    rw [map_smul]
    funext i
    exact det_scalar (((LinearMap.proj i).comp (pack r r).toLinearMap).compAlternatingMap
      (ιMulti ℂ r)) f v
  | zero => rw [map_zero,smul_zero]
  | add u v _ _ hu hv => rw [map_add,hu,hv,smul_add]
  | smul c v _ hv => rw [map_smul,hv,smul_comm]

variable {i j : P.I}

theorem transition_det (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    LinearMap.det (P.changeL j i x).toLinearMap = (P.transition i j x).val.det := by
  have he : (P.changeL j i x).toLinearMap = Matrix.toLin' (P.transition i j x).val := by
    apply LinearMap.ext
    intro v
    exact (P.changeL_apply hj hi v).trans (P.transition_apply hi hj v).symm
  rw [he,LinearMap.det_toLin']

theorem top_change (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v : ⋀[ℂ]^r (H r)) :
    exteriorPower.map r (P.read i x) (exteriorPower.map r (P.write j x) v) =
      (P.transition i j x).val.det • v := by
  rw [change P hj hi,top_action,transition_det P hi hj]

end Exterior

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
