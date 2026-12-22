module

public import ANNS.ChapterIII.WindowResolution

/-! # ANNS III.2.107. Providing the larger cutoff of a local frame -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [SigmaCompactSpace X] [T2Space X]

theorem plateau_exists (b : A.Pure n) (c : Cut a) :
    ∃ d : Cut a, ∀ x ∈ tsupport c.val, d.val =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  let := b.charted
  let := b.real ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨L,hL,hc,ha⟩ := exists_compact_between c.compact a.val.base.isOpen c.within_base
  obtain ⟨f,hf,hs,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H n) (n := ⊤) (isClosed_tsupport _) hc
  have he : tsupport (⇑f) ⊆ L := closure_minimal
    (fun x hx ↦ Classical.byContradiction fun hn ↦ hx (hs x hn)) hL.isClosed
  exact ⟨⟨f,smooth_weight P b f.contMDiff,HasCompactSupport.intro hL hs,he.trans ha⟩,
    fun _ hx ↦ hf.filter_mono (nhds_le_nhdsSet hx)⟩

theorem window_exists (b : A.Pure n) (c : Cut a) : ∃ W : Window a, W.small = c := by
  obtain ⟨d,he⟩ := plateau_exists b c
  exact ⟨⟨c,d,he⟩,rfl⟩

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
