module

public import ANNS.ChapterIII.CurveMarkedPeriods
public import ANNS.ChapterIII.PlaneCoverUniversal

/-! # ANNS v1.2 pp.516–517, III.2.177–178. The compact alternatives of uniformization -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}


open Atlas Tangent TranslationCurve TranslationCurve.PlaneCover

-- The cases are used only through the kernel recursor.
set_option genCtorIdx false in
/-- A uniformization model with actual maps. In the disk case we keep
the domain of the universal cover and the particular lifted atlas. -/
inductive Model (A : Atlas X) : Type 1 where
  | sphere (s : A.Biholo (standard 1))
  | torus (P : PeriodPair) (hP : Marked P) (u : A.Biholo (torusAtlas P))
  | hyperbolic {Y : Type} [t : TopologicalSpace Y] [sc : SimplyConnectedSpace Y]
      {p : Y → X} (hp : IsCoveringMap p)
      (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

theorem punctured_noncompact : ¬CompactSpace Kazama.starPlane := by
  intro h
  have hc := isCompact_range (continuous_subtypeVal (p:=fun z : ℂ ↦ z ∈ Kazama.starPlane))
  rw [Subtype.range_coe] at hc
  have ho : IsClopen (Kazama.starPlane : Set ℂ) := ⟨hc.isClosed,Kazama.starPlane.isOpen⟩
  have he := ho.eq_univ ⟨1,one_ne_zero⟩
  have hz : (0 : ℂ) ∈ (Kazama.starPlane : Set ℂ) := he.symm ▸ mem_univ _
  exact (show (0:ℂ) ≠ 0 from hz) rfl

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)

include b in
theorem from_cover [SimplyConnectedSpace Y] {p : Y → X} (hp : IsCoveringMap p) :
    Nonempty (Model A) := by
  rcases classification b hp with h|h|h|t|h
  · obtain ⟨e⟩ := h
    exact ⟨.sphere e⟩
  · obtain ⟨e⟩ := h
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ) e.toHomeomorph.compactSpace).elim
  · obtain ⟨e⟩ := h
    exact (punctured_noncompact e.toHomeomorph.compactSpace).elim
  · obtain ⟨P,hP,⟨u⟩⟩ := marked_model t
    exact ⟨.torus P hP u⟩
  obtain ⟨u⟩ := h
  exact ⟨.hyperbolic hp u⟩

include b in
theorem uniformized : Nonempty (Model A) := by
  obtain ⟨Y,t,h,p,hp⟩ := universal_cover A
  exact from_cover b hp

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
