module

public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterIII.GoodAlternating
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # ANNS p.404. Exterior powers, alternating coordinates and the minors of the transition. -/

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

abbrev Indices (r k : ℕ) := ↥(Set.powersetCard (Fin r) k)

def ordering (r k : ℕ) : Fin (r.choose k) ≃ Indices r k :=
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Indices,Set.powersetCard.card,Nat.card_fin])).symm

def pack (r k : ℕ) : (⋀[ℂ]^k (H r)) ≃ₗ[ℂ] H (r.choose k) :=
  ((Pi.basisFun ℂ (Fin r)).exteriorPower k).equivFun.trans
    (LinearEquiv.funCongrLeft ℂ ℂ (ordering r k))

theorem pack_apply (a : Fin k → H r) (i : Fin (r.choose k)) :
    pack r k (ιMulti ℂ k a) i =
      (Matrix.of fun p q ↦ a p (Set.powersetCard.ofFinEmbEquiv.symm (ordering r k i) q)).det := by
  change ((Pi.basisFun ℂ (Fin r)).exteriorPower k).equivFun (ιMulti ℂ k a)
    (ordering r k i) = _
  rw [Module.Basis.equivFun_apply,basis_repr_apply,ιMultiDual_apply_ιMulti]
  rfl

theorem good_wedge {a : X → Fin k → H r} (h : ∀ i, A.Good (fun z ↦ a z i) x) :
    A.Good (fun z ↦ pack r k (ιMulti ℂ k (a z))) x :=
  good_alternating ((pack r k).toLinearMap.compAlternatingMap (ιMulti ℂ k)) h

theorem change_good {f : X → H r →L[ℂ] H s} (h : A.Good f x) (v : ⋀[ℂ]^k (H r)) :
    A.Good (fun z ↦ pack s k (exteriorPower.map k (f z).toLinearMap v)) x := by
  have hv : v ∈ Submodule.span ℂ (Set.range (ιMulti ℂ k (M := H r))) := by
    rw [ιMulti_span]
    trivial
  induction hv using Submodule.span_induction with
  | mem v h' =>
    obtain ⟨a,rfl⟩ := h'
    simp_rw [map_apply_ιMulti]
    exact good_wedge (a := fun z ↦ f z ∘ a) fun i ↦ h.clm_apply (good_const (a i))
  | zero =>
    simp_rw [map_zero]
    exact good_const _
  | add u v _ _ hu hv =>
    simp_rw [map_add]
    exact hu.add hv
  | smul c v _ hv =>
    simp_rw [map_smul]
    exact (good_const c).smul hv

end Exterior

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
