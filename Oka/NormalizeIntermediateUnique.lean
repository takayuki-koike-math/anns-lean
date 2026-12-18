module

public import Oka.NormalizeIntermediate
public import Oka.NormalizeBranchRegular

/-! Uniqueness and functoriality of intermediate algebras of arbitrary modifications. -/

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

theorem inclusion_unique (e : directStalk u p →ₐ[baseStalk A p] imageStalk A p) :
    e = h.inclusion p := by
  obtain ⟨d,hd,f⟩ := h.direct_denominator p
  apply AlgHom.ext
  intro z
  obtain ⟨b,k⟩ := f z
  have i (l : directStalk u p →ₐ[baseStalk A p] imageStalk A p) :
      l z * scalarAt A p d = scalarAt A p b := by
    have t := congrArg l k
    rw [map_mul,l.commutes,l.commutes] at t
    exact t
  apply sub_eq_zero.mp
  apply mem_nonZeroDivisors_iff_right.mp (scalar_regular h.target hd)
  rw [sub_mul,i,i,sub_self]

variable {W : Type} [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
variable [SecondCountableTopology W] {C : Functions W} {l : TopCat.of W ⟶ TopCat.of Y}

theorem inclusion_change (v : Grauert.Map C B l) (k : IsModification (v.comp u)) (p : X) :
    (k.inclusion p).comp (changeSource u v p) = h.inclusion p :=
  h.inclusion_unique _

theorem intermediate_mono (v : Grauert.Map C B l) (k : IsModification (v.comp u)) (p : X) :
    h.intermediate p ≤ k.intermediate p := by
  rintro _ ⟨x,rfl⟩
  exact ⟨changeSource u v p x,DFunLike.congr_fun (h.inclusion_change v k p) x⟩

theorem intermediate_normal (n : Normal B) (p : X) : h.intermediate p = ⊤ := by
  rw [intermediate,← h.inclusion_unique (h.imageAlgebraEquiv n p).symm.toAlgHom,AlgHom.range_eq_top]
  exact (h.imageAlgebraEquiv n p).symm.surjective

end IsModification
end Oka.Grauert.Normalize
