module

public import ANNS.ChapterIII.DolbeaultProbeDisplay

/-! # ANNS III.2.120. Coordinate maps and support of the real probes -/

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
abbrev Rows (a : P.Inside ⊤) (p q : ℕ) := RSlot a.val.dim r p q
abbrev Domain (a : P.Inside ⊤) := realDomain a.val.domain

def inject (i : Rows a p q) : RTest a.val.domain →L[ℂ] D.Global p q :=
  (probe D a (relabel a.val.dim r p q i)).comp (inComplex _)

theorem inject_column (i : Rows a p q) (ψ : RTest a.val.domain) :
    columnAt D a (inject D a i ψ) = scale (multiplier ψ) (basis a.val.domain i) := by
  apply value_ext
  intro z hz
  rw [value_scale,value_basis hz]
  exact column_probe D a _ _ ⟨z,hz⟩

def mixed (p q : ℕ) : D.Global p q →ₗ[ℂ] P.MixedForm ⊤ :=
  (P.asMixed ⊤ p q).comp (D.readForm p q).toLinearMap

def carriage (L : Set (Paired.Model a.val.dim)) : Set X :=
  a.val.e.symm '' (Paired.join a.val.dim '' L)

omit [T2Space X] in
theorem carriage_sub {L : Set (Paired.Model a.val.dim)} (hl : L ⊆ Domain a) :
    carriage a L ⊆ a.val.base :=
  image_subset_iff.mpr (image_subset_iff.mpr fun _ hy ↦ a.val.from_domain (hl hy))

omit [T2Space X] in
theorem carriage_compact {L : Set (Paired.Model a.val.dim)}
    (hl : L ⊆ Domain a) (hc : IsCompact L) : IsCompact (carriage a L) :=
  carrier_compact a (hc.image (Paired.join _).continuous) (image_subset_iff.mpr hl)

theorem inject_support (i : Rows a p q) (ψ : RTest a.val.domain)
    {L : Set (Paired.Model a.val.dim)} (hs : tsupport ψ ⊆ L) :
    Supported (mixed D p q (inject D a i ψ)) (carriage a L) := by
  have he := probe_support D a (relabel a.val.dim r p q i) (inComplex _ ψ)
  intro c z hz
  exact he c z fun h' ↦ hz (image_mono
    ((support_substitute (Paired.join a.val.dim).symm ψ).trans (image_mono hs)) h')

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
