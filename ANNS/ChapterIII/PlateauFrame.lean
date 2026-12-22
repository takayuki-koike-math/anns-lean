module

public import ANNS.ChapterIII.DisplayPlateau
public import ANNS.ChapterIII.AtFibreCoordinates

/-! # ANNS III.2.113. Finite local families of tests spanning the entire fibre -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

variable {a : P.Inside ⊤}

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_at (b : A.Pure n) {x : X} (hx : x ∈ a.val.base) :
    ∃ c : Cut a,c.val =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  let := b.charted
  let := b.real ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨L,hL,hc,ha⟩ := exists_compact_between isCompact_singleton a.val.base.isOpen
    (singleton_subset_iff.mpr hx)
  obtain ⟨f,hf,hs,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H n) (n := ⊤) isClosed_singleton hc
  have he : tsupport (⇑f) ⊆ L := closure_minimal
    (fun x hx ↦ Classical.byContradiction fun hn ↦ hx (hs x hn)) hL.isClosed
  exact ⟨⟨f,smooth_weight P b f.contMDiff,HasCompactSupport.intro hL hs,he.trans ha⟩,
    hf.filter_mono (nhds_le_nhdsSet (mem_singleton x))⟩

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem local_basis (c : Cut a) (z : a.val.domain) (hc : c.val (a.val.e.symm z) = 1)
    (v : Tests P p q) :
    atFibre g h p q (a.val.e.symm z) v =
      ∑ i : Slot a.val.dim r p q,coord i (values v.val a z) •
        atFibre g h p q (a.val.e.symm z) (c.test i) := by
  let t : Tests P p q := ∑ i : Slot a.val.dim r p q,coord i (values v.val a z) • c.test i
  have he : atFibre g h p q (a.val.e.symm z) v = atFibre g h p q (a.val.e.symm z) t := by
    have he : readAt p q a z v = readAt p q a z t := by
      have hv (i : Slot a.val.dim r p q) : readAt p q a z (c.test i) = unit i := by
        change values (c.test i).val a z = _
        rw [c.test_values,hc,Complex.ofReal_one,one_smul]
      simp only [t,map_sum,map_smul,hv]
      exact (expand_test a z v).symm
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,atFibre_ker,LinearMap.mem_ker,map_sub,
      he,sub_self]
  simpa only [t,map_sum,map_smul] using he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
