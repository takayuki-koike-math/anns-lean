module

public import ANNS.ChapterIII.ProjectionJacobian

/-! # ANNS III.2.99. Complementary minors and the distinguished direction of each complex splitting -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

variable (β : H n ≃L[ℂ] ℂ × H p)

open Matrix Positivity OneOne
open scoped Matrix ComplexConjugate ENNReal
variable (b : Fin 1 ⊕ Fin p ≃ Fin n)

def projRows : Matrix (Fin p) (Fin n) ℂ := LinearMap.toMatrix' (proj β).toLinearMap

theorem packed_rows {D : Matrix (Fin 1) (Fin n) ℂ} {A : Matrix (Fin p) (Fin n) ℂ}
    (he : LinearMap.toMatrix' (packed β b).toLinearMap = rows b D A) : A = projRows β := by
  ext i j
  have h := congrArg (fun M ↦ M (b (.inr i)) j) he
  simp only [rows,submatrix_apply,Equiv.symm_apply_apply,id_eq,fromRows_apply_inr,
    LinearMap.toMatrix'_apply] at h
  exact h.symm.trans (pack_right b (β (Pi.single j 1)) i)

theorem packed_cols {M : Matrix (Fin n) (Fin 1) ℂ} {B : Matrix (Fin n) (Fin p) ℂ}
    (he : LinearMap.toMatrix' (packed β b).symm.toLinearMap = cols b M B) (i : Fin n) :
    M i 0 = dir β i := by
  have h := congrArg (fun T ↦ T i (b (.inl 0))) he
  simp only [cols,submatrix_apply,Equiv.symm_apply_apply,id_eq,fromCols_apply_inl,
    LinearMap.toMatrix'_apply] at h
  have hp : (pack b).symm (Pi.single (b (.inl 0)) 1) = (1,0) := by
    ext j <;> simp [pack]
  change β.symm ((pack b).symm (Pi.single (b (.inl 0)) 1)) i = M i 0 at h
  rw [hp] at h
  exact h.symm

theorem projection_minor (j : Fin n) :
    (rows b (singleRow j) (projRows β)).det =
      dir β j * LinearMap.det (packed β b).toLinearMap := by
  let F := LinearMap.toMatrix' (packed β b).toLinearMap
  let G := LinearMap.toMatrix' (packed β b).symm.toLinearMap
  obtain ⟨D,A,ha⟩ := rows_decomp b F
  obtain ⟨M,B,hb⟩ := cols_decomp b G
  have hfg : F * G = 1 := by
    unfold F G
    rw [← LinearMap.toMatrix'_comp,LinearEquiv.comp_coe]
    simp
  have hinv := congrArg Matrix.det hfg
  rw [det_mul,det_one] at hinv
  have h := hfg
  rw [ha,hb] at h
  have hm := complementary_minor b h (singleRow j)
  rw [packed_rows β b ha,singleRow_det,packed_cols β b hb,← hb] at hm
  rw [← LinearMap.det_toMatrix']
  change _ = dir β j * F.det
  rw [← hm,mul_assoc,mul_comm G.det,hinv,mul_one]

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
