module

public import ANNS.ChapterIII.ClutchingLogarithm
public import ANNS.ChapterIII.ClosedLogChern
public import ANNS.ChapterIII.DiskContractionLog

/-! # ANNS III.2.25. A transition represents zero in H²(ℙ¹, ℤ) exactly when its winding vanishes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass


abbrev H2 := Hs (GX Line ℤ) 2

def classOf (g : WindMap) : H2 := ContinuousAtlas.chern (X := Line) (clutch g)

theorem classOf_zero (g : WindMap) (h : wind g = 0) : classOf g = 0 := by
  obtain ⟨l,hl⟩ := log_of_wind_zero g h
  exact zero_of_logs (total (X := Line) (clutch g)) (edges (X := Line) (clutch g))
    (ContinuousAtlas.closed (X := Line) (clutch g)) (logs l) (logs_closed l) (logs_exp g l hl)

theorem wind_zero (g : WindMap) (h : classOf g = 0) : wind g = 0 := by
  obtain ⟨s⟩ := split_of_zero (X := Line) (clutch g) h
  obtain ⟨l,hl⟩ := disk_log 0 (s.value 0) (s.cont 0)
  obtain ⟨k,hk⟩ := disk_log 1 (s.value 1) (s.cont 1)
  apply wind_exp g (l-k)
  intro z
  have hs := s.relation 1 0 (annulusMap z) (annulus_small 1 z) (annulus_small 0 z)
  rw [clutch_transition] at hs
  rw [ContinuousMap.sub_apply,exp_sub,hl,hk,← hs,mul_comm,div_eq_mul_inv,mul_assoc,
    mul_inv_cancel,mul_one]

theorem classOf_eq_zero_iff (g : WindMap) : classOf g = 0 ↔ wind g = 0 :=
  ⟨wind_zero g,classOf_zero g⟩


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
