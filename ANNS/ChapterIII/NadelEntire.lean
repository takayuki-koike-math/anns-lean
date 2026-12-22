module

public import ANNS.ChapterIII.NadelFits

/-! # ANNS III.2.135. A single display covering a weakly complete manifold -/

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


variable (d : P.Display)


include h in
theorem solve_entire (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) (hd : ∀ x,x ∈ d.base)
    {t : DistributionColumn d.domain 1}
    (ht : ∀ i,t i ∈ forms (Current d.domain) d.dim n (q+1))
    (hf : Framed s d n (q+1) t) (hz : dbarColumn t = 0) :
    ∃ v : DistributionColumn d.domain 1, (∀ i,v i ∈ forms (Current d.domain) d.dim n q) ∧
      Framed s d n q v ∧ dbarColumn v = t := by
  obtain ⟨a,δ,ha⟩ := reg hg ⟨φ,hφ⟩ hc hp hs
  have he : (⊤ : Opens X) ≤ d.base := fun x _ => hd x
  let T := P.restrictCurrent n (q+1) he (d.assembleCurrent t ht)
  have hT : T.val ⟨d,le_top⟩ = t := d.assembleCurrent_column t ht
  have hw : Weighted g h s T := by
    apply (weighted_iff_framed g h ha.increases).mpr
    exact fun x _ => ⟨d,le_top,hd x,by rw [hT]; exact hf⟩
  have hZ : P.currentDbar ⊤ n (q+1) T = 0 := by
    apply CurrentForm.ext
    intro b hb i
    change dbarColumn (T.val ⟨b,hb⟩) i = 0
    rw [P.currentDbar_change T b d hb le_top (hb.trans he),hT,hz,map_zero]
    rfl
  obtain ⟨U,hu,hU⟩ := global_exact g h hg hφ hc hp hs reg hw hZ
  obtain ⟨f,hm,hM,hD⟩ := (weighted_top g h hφ ha.increases).mp hu
  refine ⟨U.val ⟨d,le_top⟩,U.degree d le_top,frame_of_represents g h ha.increases
    ⟨hm,hM⟩ hD d le_top,?_⟩
  change (P.currentDbar ⊤ n q U).val ⟨d,le_top⟩ = _
  rw [hU,hT]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
