module

public import ANNS.ChapterIII.CycleCutoff

/-! # ANNS III.2.97. Multiplication by a cutoff produces an actual compactly supported smooth test -/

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

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

variable (g : Form h a C k) (χ : Cutoff h a (supp h a C g ∩ A))

def cut : Test h a C K k := by
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  let V := C.formCover (Fin k)
  exact ⟨V.smoothMultiply χ.weight χ.smooth g,tsupport χ.weight,χ.compact,
    V.smoothMultiply_supported_scalar χ.weight χ.smooth g⟩

theorem field_cut (x : R.space) :
    field h a C (cut h a C K g χ).val x = χ.weight x • field h a C g x := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  unfold field scalarForm
  change ScalarLineForms.scalarFormEquiv _ _ ((C.formCover (Fin k)).glue
    ((C.formCover (Fin k)).smoothMultiply χ.weight χ.smooth g) x) = _
  rw [SmoothBundle.CoordinateCover.smoothMultiply_glue,map_smul]

theorem field_cut_eq {x : R.space} (hx : x ∈ A) :
    field h a C (cut h a C K g χ).val x = field h a C g x := by
  rw [field_cut]
  by_cases hs : x ∈ supp h a C g
  · have he : χ.weight x = 1 := (χ.one_near _ ⟨hs,hx⟩).eq_of_nhds
    rw [he,one_smul]
  rw [field_off h a C g hs]
  apply ContinuousAlternatingMap.ext
  intro v
  exact smul_zero (χ.weight x)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
