module

public import ANNS.ChapterIII.ComplexSpacePeak
public import ANNS.ChapterIII.LogSectionPotentials
public import ANNS.ChapterIII.IrreducibleComponents

/-! # ANNS III.2.130. The maximum principle on each connected component of a compact complex space -/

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

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

theorem component_nhds (a : IsComplexSpace R) (p : R.space) :
    connectedComponent p ∈ 𝓝 p := by
  obtain ⟨V,hv,he,_⟩ := Components.finite_near a p
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  have hs : y ∈ ⋃ i, Components.family R i := by rw [Components.family_cover a]; trivial
  obtain ⟨i,hi⟩ := mem_iUnion.mp hs
  have hm : p ∈ Components.family R i :=
    (show i ∈ {j | p ∈ Components.family R j} by rw [← he]; exact ⟨y,hi,hy⟩)
  exact (Components.piece_properties a i).2.1.isPreconnected.closure.subset_connectedComponent hm hi

theorem component_open (a : IsComplexSpace R) (p : R.space) :
    IsOpen (connectedComponent p) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [connectedComponent_eq hx]
  exact component_nhds a _

theorem compact_peak [CompactSpace R.space] (hu : PshOn (base h) u univ) (x : R.space) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  have hc := (isClosed_connectedComponent (x := x)).isCompact
  have hp : PshOn (base h) u (connectedComponent x) := fun y _ ↦ hu y trivial
  obtain ⟨z,hz,hm⟩ := (PshOn.upper hp).exists_isMaxOn ⟨x,mem_connectedComponent⟩ hc
  have e := PshOn.maximum hp (component_open h x) isPreconnected_connectedComponent
    (fun _ hy ↦ hm hy) hz rfl
  filter_upwards [component_nhds h x] with y hy
  exact (e y hy).trans (e x mem_connectedComponent).symm

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
