module

public import ANNS.ChapterIII.PshImageGerm
public import ANNS.ChapterIII.DiskCriterionAtlas

/-! # ANNS III.2.88. Sufficiency at every smooth point, even on a space singular elsewhere. -/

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

open ANNS.OneVariable Tangent Metric

theorem disks_at_smooth (h : IsComplexSpace R) (hr : Reduced R) (hx : NonSingularAt R x)
    (hu : UpperSemicontinuous u) (hd : DiskTest R u) :
    PshAt (base h) u x := by
  obtain ⟨_,hn⟩ := hx
  obtain ⟨a,_⟩ := hn.patch
  have hc : UpperSemicontinuous (u ∘ a.i.val.base) := hu.comp a.i.val.base.hom.continuous
  have hp := Atlas.psh_of_disks (A := Atlas.domain a.V) hc (hd.comp a.i)
  have hy := open_push h hr a.i a.center (P := ps) (v := u)
    ((Atlas.space_psh.mpr hp) a.center trivial)
  rwa [a.atCenter] at hy

theorem disk_criterion_manifold (hm : IsComplexManifold R) (hu : UpperSemicontinuous u) :
    PshOn (base (example_2_31_i hm)) u univ ↔ DiskTest R u :=
  ⟨disk_necessary,fun hd p _ ↦ disks_at_smooth _ (Components.manifold_reduced hm)
    (hm.chart p) hu hd⟩

theorem disk_criterion_smooth_reduction (h : IsComplexSpace R)
    (hm : IsComplexManifold (object R)) (hu : UpperSemicontinuous u) :
    PshOn (base h) u univ ↔ DiskTest R u := by
  refine (reduction_global h (P := ps)).trans ?_
  rw [disk_test_reduction (R := R)]
  exact disk_criterion_manifold hm (hu.comp (topology R).continuous)

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
