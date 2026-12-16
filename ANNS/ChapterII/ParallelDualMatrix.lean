module

public import ANNS.ChapterII.FlatSequenceMap
public import ANNS.ChapterI.FlatDualCocycle

/-! # ANNS II.3.65, II.3.73, II.3.83. A rectangular parallel map induces a contragredient map on the dual cocycles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open TopCat.Presheaf
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

variable {J L B C : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M C}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
open FlatDualCoefficients
local notation "cᵛ" => c.dualLinearCocycle (r := r) hc
local notation "dᵛ" => d.dualLinearCocycle (r := s) hd
local notation "hcᵛ" => c.dualLinearCocycle_flat (r := r) hc
local notation "hdᵛ" => d.dualLinearCocycle_flat (r := s) hd


def dualMatrix (a : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ)) :
    (Fin s → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun z := coordinates r (((coordinates s).symm z).comp a.toContinuousLinearMap)
  map_add' z w := by
    rw [map_add,ContinuousLinearMap.add_comp,map_add]
  map_smul' k z := by
    rw [map_smul,ContinuousLinearMap.smul_comp,map_smul]
    rfl

theorem dualMatrix_apply (a : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ))
    (z : Fin s → ℂ) (v : Fin r → ℂ) :
    (coordinates r).symm (dualMatrix a z) v = (coordinates s).symm z (a v) := by
  change (coordinates r).symm (coordinates r (((coordinates s).symm z).comp a.toContinuousLinearMap)) v = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
theorem dual_matrix (i : J) (j : L) {x : M} (hi : x ∈ c.U i) (hj : x ∈ d.U j) :
    Rect.matrix dᵛ cᵛ id (fun y ↦ dualMatrix (P.val y)) j i x =
      dualMatrix (Rect.matrix c d id P.val i j x) := by
  apply LinearMap.ext
  intro z
  apply (coordinates r).symm.injective
  apply ContinuousLinearMap.ext
  intro v
  change (coordinates r).symm (dualGroupMap B r (c.transition i (c.cover x).choose x) •
    dualMatrix (P.val x) (dualGroupMap C s (d.transition (d.cover x).choose j x) • z)) v = _
  rw [dualGroup_functional,dualMatrix_apply,dualGroup_functional,dualMatrix_apply]
  change (coordinates s).symm z _ = (coordinates s).symm z
    (d.transition j (d.cover x).choose x • P.val x (c.transition (c.cover x).choose i x • v))
  rw [c.transition_inverse i _ hi (c.cover x).choose_spec,
    d.transition_inverse _ j (d.cover x).choose_spec hj]

def dual : Rect.Hom dᵛ cᵛ id s r where
  val x := dualMatrix (P.val x)
  property j i x hj hi := by
    filter_upwards [(c.isOpen_U i).eventually_mem hi,(d.isOpen_U j).eventually_mem hj,
      P.parallel i j x hi hj] with y hy hz he
    rw [dual_matrix P hc hd i j hy hz,dual_matrix P hc hd i j hi hj,he]

end ANNS.ChapterII.LocalDeRham.LinearPull
