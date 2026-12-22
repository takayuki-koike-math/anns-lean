module

public import ANNS.ChapterIII.NadelEntire
public import ANNS.ChapterIII.NadelLocalLower
public import ANNS.ChapterIII.NadelBallMetric

/-! # ANNS III.2.135. Transport of the solution to the domain of one global coordinate -/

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


open AnalyticGeometry.Exhaustion
variable {D : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,D⟩) (hs : ∀ y,y ∈ D.source)
    (e : P.Frame ⊤) {u : H n → ℝ} {w₀ : H n → WithBot ℝ} {F : ℕ → H n → ℝ}


def Solvable (Ω : Opens (H n)) (u : H n → ℝ) : Prop :=
  ∀ (q : ℕ) (t : DistributionColumn Ω 1),
    (∀ i,t i ∈ forms (Current Ω) n n (q+1)) → Fits Ω u n (q+1) t → dbarColumn t = 0 →
    ∃ v : DistributionColumn Ω 1, (∀ i,v i ∈ forms (Current Ω) n n q) ∧
      Fits Ω u n q v ∧ dbarColumn v = t

include hd hs e in
theorem solve_chart (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hu : RepOn D.target u w₀)
    (hF : Representation.Regularizes D.target u w₀ (fun v => (OneOne.h (1:OneOne.Mat n) v v).re) F)
    {Ω : Opens (H n)} (he : D.target = Ω) : Solvable Ω u := by
  let d := P.display ⟨n,D⟩ hd e
  have hD : ∀ x,x ∈ d.base := global_display hd hs e
  have hΩ : d.domain = Ω := by
    ext z
    change z ∈ D.target ∧ D.symm z ∈ d.base ↔ _
    exact (and_iff_left (hD _)).trans (Set.ext_iff.mp he z)
  rw [← hΩ]
  let s := Multiplier.from_chart hd hs e hu
  have ha : s.weight d ∘ d.e.symm =ᵐ[MeasureTheory.volume.restrict (d.domain : Set _)] u := by
    have hl : ∀ᵐ x ∂dV g,s.weight d x = u (D x) := from_chart_weight g hd hs e hu
    filter_upwards [ae_in_display g d hl,ae_restrict_mem d.domain.isOpen.measurableSet] with z hz ht
    change s.weight d (d.e.symm z) = _
    exact hz.trans (congrArg u (D.right_inv ht.1))
  obtain ⟨hc,hr⟩ := from_chart_lower g hd hs e hu hF
  let h := chartLine d hD (fun _ => 0) contDiffOn_const
  intro q t ht hf hz
  have hf' : Framed s d n (q+1) t := fits_chart.mpr (hf.ae ha.symm)
  obtain ⟨v,hv,hw,hz'⟩ := solve_entire g h d hg hφ (lowerScale_continuous g hd hs)
    (lowerScale_pos g D) hc hr hD ht hf' hz
  exact ⟨v,hv,(fits_chart.mp hw).ae ha,hz'⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
