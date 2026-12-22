module

public import ANNS.ChapterIII.UniformDirUnivalent
public import ANNS.ChapterIII.UniformLindelof

/-! # ANNS III.2.176. Koebe uniformization and the genus criterion of III.2.178. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open TopologicalSpace MeasureTheory
open ComplexGeometry.AnalyticGeometry.CurveIndex

variable [T2Space X] (b : A.Pure 1)

include b in
theorem open_uniformization [LindelofSpace X] [SimplyConnectedSpace X] :
    OpenUniformization A := by
  intro hn
  let _ := b.charted
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H 1) X
  let _ := sigma_compact b
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  obtain ⟨D,_⟩ := Surface.exists_surface b
  obtain ⟨P⟩ := Surface.Dipole.exists_dipole D p
  exact P.pole.classify D.b hn P.univalent

variable [SecondCountableTopology X]

include b in
/-- ANNS III.2.176. No assumption of a Green function, uniformization, or a prior
embedding in the plane. -/
theorem theorem_2_176 [SimplyConnectedSpace X] :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∨
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) :=
  AnalyticGeometry.CurveIndex.theorem_2_176 b (open_uniformization b)

variable [CompactSpace X] [ConnectedSpace X]

include b in
/-- ANNS III.2.178, last case. The cover needs no auxiliary topological assumptions. -/
theorem lemma_2_178_disk (hp : IsCoveringMap G) [SimplyConnectedSpace Y] :
    1 < genus A ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) := by
  let _ := covering_hausdorff hp
  let _ := cover_lindelof hp
  exact AnalyticGeometry.CurveIndex.lemma_2_178_disk b hp
    (open_uniformization (Lift.pure A _ b))

end ANNS.ChapterIII.Uniformization
