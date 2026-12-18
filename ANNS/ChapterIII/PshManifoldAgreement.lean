module

public import ANNS.ChapterIII.PshAtlasJoint

/-! # ANNS III.2.87. Intrinsic comparison for any locally ringed complex manifold and compatibility with taking the reduced space. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

theorem reduction_on (h : IsComplexSpace R) {P : Condition E} {v : R.space → E} :
    HasOn (base h) P v A ↔ HasOn (base (complex h)) P (v ∘ topology R) (topology R ⁻¹' A) :=
  (on_reduction_set h).trans (same_reduced _ (reduced R)).symm.iff_on

theorem reduction_global (h : IsComplexSpace R) {P : Condition E} {v : R.space → E} :
    HasOn (base h) P v univ ↔ HasOn (base (complex h)) P (v ∘ topology R) univ :=
  reduction_on h

variable (hm : IsComplexManifold R)

theorem manifold_psh :
    PshOn (base (example_2_31_i hm)) u A ↔ hm.chart.atlas.PshOn u A :=
  (same_manifold hm).iff_on.trans Atlas.oka_psh

theorem manifold_strict :
    StrictPshOn (base (example_2_31_i hm)) u A ↔ hm.chart.atlas.StrictPshOn u A :=
  (same_manifold hm).iff_on.trans Atlas.oka_strict

theorem manifold_Ck (ho : IsOpen A) :
    CkOn (base (example_2_31_i hm)) l g A ↔ hm.chart.atlas.RealCOn l g A :=
  (same_manifold hm).iff_on.trans (Atlas.oka_Ck ho)

theorem manifold_Ck_psh (ho : IsOpen A) :
    CkPshOn (base (example_2_31_i hm)) l g A ↔
      hm.chart.atlas.RealCOn l g A ∧ hm.chart.atlas.PshOn (Plane.ofReal g) A :=
  (same_manifold hm).iff_on.trans (Atlas.oka_Ck_psh ho)

theorem manifold_Ck_strict (ho : IsOpen A) :
    CkStrictOn (base (example_2_31_i hm)) l g A ↔
      hm.chart.atlas.RealCOn l g A ∧ hm.chart.atlas.StrictPshOn (Plane.ofReal g) A :=
  (same_manifold hm).iff_on.trans (Atlas.oka_Ck_strict ho)

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
