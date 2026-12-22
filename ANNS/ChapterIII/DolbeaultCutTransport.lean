module

public import ANNS.ChapterIII.DolbeaultLocalProduct
public import ANNS.ChapterIII.PartitionCutoff

/-! # ANNS III.2.120. Moving the cutoff to the paired real domain with exact support control -/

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

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [CompactSpace X]
open AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {y : Paired.Model a.val.dim}

omit [T2Space X]

def chartMap (x : X) := (Paired.join a.val.dim).symm (a.val.e x)

def patch (W : Set (Paired.Model a.val.dim)) : Set X :=
  (a.val.base : Set X) ∩ chartMap a ⁻¹' W

theorem of_base (hx : x ∈ a.val.base) : chartMap a x ∈ Domain a :=
  in_real (a.val.to_domain hx)

theorem patch_open {W : Set (Paired.Model a.val.dim)} (ho : IsOpen W) :
    IsOpen (patch a W) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hc : ContinuousAt (chartMap a) y :=
    (Paired.join _).symm.continuousAt.comp (a.val.e.continuousAt (a.val.source hy.1))
  exact inter_mem (a.val.base.isOpen.mem_nhds hy.1) (hc (ho.mem_nhds hy.2))

variable (c : Cut a)

theorem clip_smooth :
    ChartFunction a (tsupport c.val) (fun z ↦ (c.val (a.val.e.symm z) : ℂ)) :=
  ⟨c.smooth a,fun _ _ hn ↦ by rw [image_eq_zero_of_notMem_tsupport hn,Complex.ofReal_zero]⟩

theorem clip_support : tsupport (clip a (fun z ↦ (c.val (a.val.e.symm z) : ℂ))) ⊆
    a.val.e '' tsupport c.val :=
  closure_minimal (fun _ h ↦ Classical.byContradiction fun hn ↦ h ((clip_smooth a c).zero_out hn))
    (image_compact c.compact c.within_base).isClosed

def cutTest : RTest a.val.domain :=
  inReal a.val.domain ⟨_,(clip_smooth a c).contDiff c.compact c.within_base,
    (clip_smooth a c).compact c.compact c.within_base,
    (clip_support a c).trans (image_sub c.within_base)⟩

theorem cutTest_apply (hx : x ∈ a.val.base) :
    cutTest a c (chartMap a x) = (c.val x : ℂ) := by
  change clip a (fun z ↦ (c.val (a.val.e.symm z) : ℂ))
    (Paired.join a.val.dim ((Paired.join a.val.dim).symm (a.val.e x))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,clip_in _ (a.val.to_domain hx),
    a.val.e.left_inv (a.val.source hx)]

theorem cutTest_support :
    tsupport (cutTest a c) ⊆ chartMap a '' tsupport c.val := by
  let φ : Test a.val.domain := ⟨_,(clip_smooth a c).contDiff c.compact c.within_base,
    (clip_smooth a c).compact c.compact c.within_base,
    (clip_support a c).trans (image_sub c.within_base)⟩
  change _ ⊆ ((Paired.join a.val.dim).symm ∘ a.val.e) '' tsupport c.val
  rw [image_comp]
  exact (support_substitute (Paired.join _) φ).trans (image_mono (clip_support a c))

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
