module

public import ANNS.ChapterIII.NadelSmallDisplay
public import ANNS.ChapterIII.NadelResolution

/-! # ANNS III.2.135. The positive-degree local lemma for semipositive singular metrics -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


theorem local_exact (ha : IncreasesTo g a s) (hs : s.Semipositive) :
    LocalExact g h s n := by
  intro q U x hx t hw hz
  obtain ⟨d,i,hd,hf⟩ := (weighted_iff_framed g h ha).mp hw x hx
  have he : d.dim = n := (Atlas.dim_eq d.admitted (d.source hd)).symm.trans (b x)
  obtain ⟨e,hy,j,v,hv,hD⟩ := local_display d hd hs he i hf hz
  refine ⟨e.base,hy,j,v,(weighted_iff_framed g h ha).mpr ?_,hD⟩
  exact fun _ h => ⟨e,le_rfl,h,hv⟩

theorem kernel_vanishing (ha : IncreasesTo g a s)
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) (q : ℕ) :
    Subsingleton ((kernelSheaf g h ha n).H (q+1)) :=
  kernel_vanishing_of_local g h ha hg hφ hc hp hs reg
    (local_exact g h ha (hs.semipositive g (fun y => (hp y).le))) q


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
