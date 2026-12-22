module

public import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # ANNS III.2.136. The intrinsic hyperplane in the space of all global sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open ProjectiveAtlas
variable {L} (b : H n ≃ₗ[ℂ] Global L)

def coordinateDual : H n ≃ₗ[ℂ] Module.Dual ℂ (Global L) :=
  (dotProductEquiv ℂ (Fin n)).trans b.symm.dualMap

def dualLines : ℙ ℂ (H n) ≃ ℙ ℂ (Module.Dual ℂ (Global L)) where
  toFun := Projectivization.map (coordinateDual b).toLinearMap (coordinateDual b).injective
  invFun := Projectivization.map (coordinateDual b).symm.toLinearMap (coordinateDual b).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]

variable [FiniteDimensional ℂ (Global L)]

def inBasis : ℙ ℂ (H n) ≃ ProjectiveAtlas.Hyperplane (Global L) :=
  (dualLines b).trans (duality _)

theorem inBasis_mk {v : H n} (hv : v ≠ 0) :
    (inBasis b (Projectivization.mk ℂ v hv)).carrier = LinearMap.ker (coordinateDual b v) :=
  duality_mk _ (fun h => hv ((coordinateDual b).injective (h.trans (map_zero _).symm)))

theorem evaluation_kernel {F : X → ℙ ℂ (H n)} (hs : BySections b.toLinearMap F) (x : X) :
    (inBasis b (F x)).carrier = LinearMap.ker (ev L x) := by
  obtain ⟨i,hi⟩ := L.data.cover x
  let e := L.data.localFrame i
  obtain ⟨hn,he⟩ := hs e x hi
  rw [he,inBasis_mk]
  have hc : coordinateDual b (coords b.toLinearMap e x) = evalFrame L e x := by
    have hw : coords b.toLinearMap e x =
        (dotProductEquiv ℂ (Fin n)).symm ((evalFrame L e x).comp b.toLinearMap) := by
      apply funext
      intro j
      have h := DFunLike.congr_fun ((dotProductEquiv ℂ (Fin n)).apply_symm_apply
        ((evalFrame L e x).comp b.toLinearMap)) (Pi.single j 1)
      change _ ⬝ᵥ Pi.single j (1:ℂ) = _ at h
      rw [dotProduct_single_one] at h
      exact h.symm
    rw [hw,coordinateDual,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    ext s
    rw [LinearEquiv.dualMap_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,b.apply_symm_apply]
  rw [hc]
  exact Submodule.ext fun s => eval_zero_iff L e hi s

theorem independent_of_basis {F : X → ℙ ℂ (H n)} (hs : BySections b.toLinearMap F)
    (d : H m ≃ₗ[ℂ] Global L) {G : X → ℙ ℂ (H m)} (ht : BySections d.toLinearMap G) :
    inBasis b ∘ F = inBasis d ∘ G := by
  funext x
  have he := (evaluation_kernel b hs x).trans (evaluation_kernel d ht x).symm
  change inBasis b (F x) = inBasis d (G x)
  generalize inBasis b (F x) = r at *
  generalize inBasis d (G x) = s at *
  cases r
  cases s
  congr

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
