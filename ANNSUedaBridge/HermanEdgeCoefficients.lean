module

public import ANNSUedaBridge.HermanEdgeFunctions

/-! # ANNS III.3.11. The two coefficients in the differential equation of the coordinate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
def wallBar (A d : ℝ) (F : ℂ → ℂ) := wallPiece A d slopeCut F
def wallDz (A d : ℝ) (F : ℂ → ℂ) :=
  wallBar A d F + wallPiece A d valueCut (deriv F)

theorem Slopes.edge_data (v : Slopes N) (l : 1 ≤ A) (p : 0 ≤ d) (j : EdgeJet d 4 M F) :
    Edges A d (edgeMass N M) (wallBar A d F) ∧
    Edges A d (edgeMass N M) (wallDz A d F) := by
  obtain ⟨u,w⟩ := edge_source l p v.change (j.trim (by norm_num))
  have f : EdgeJet d 3 M (deriv F) := (j.trim (show (3:ℝ)+1 ≤ 4 by norm_num)).derivative
  obtain ⟨s,t⟩ := edge_source l p v.value f
  have := u.nonneg
  refine ⟨⟨_,_,u.weaken (by linarith),w.weaken (by linarith),rfl⟩,
    ⟨_,_,(u.add s).weaken (by linarith),(w.add t).weaken (by linarith),?_⟩⟩
  ext1 z
  simp only [wallDz,wallBar,wallPiece,vertical,Pi.add_apply]
  abel

theorem edge_correction (l : 1 ≤ A) (p : 0 ≤ d) (j : EdgeJet d 4 M F)
    (v : Slopes N) (m : edgeMass N M ≤ 1/16) :
    ∃ P, RealCorrection A (edgeMass N M) (wallBar A d F) (wallDz A d F) P := by
  obtain ⟨a,b⟩ := v.edge_data l p j
  exact Edges.correction (zero_lt_one.trans_le l) a b m
end Herman
end
end ANNS.ChapterIII.Dynamics
