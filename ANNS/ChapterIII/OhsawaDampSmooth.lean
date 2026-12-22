module

public import ANNS.ChapterIII.OhsawaSmoothRepresentation
public import ANNS.ChapterIII.NadelDampedCurvature

/-! # ANNS III.2.196. Choosing a plurisubharmonic weight for the individual smooth datum. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2640000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)]
variable {P : Presentation A V 1}
open ANNS.NonnegativeCohomology Dolbeault
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)
open DisplayProbe Positivity TensorProduct
variable {φ : X → ℝ} {v : P.Form ⊤ p q}
local notation "ι₀" => P.asMixed ⊤ p q
open Nadel
open Fundamental.Metric (PshExhaustion)
open Plurisubharmonic Plurisubharmonic.Strict

theorem damp_smooth_l2 (s : PshExhaustion A φ) (v : P.Form ⊤ p q) :
    ∃ (ψ : X → ℝ) (d : Damping A ψ), ∃ u,
      asDistribution g (dampMetric h d) p q u = P.embedForm ⊤ p q v := by
  let := A.locallyCompact
  let f : X → ℝ := fun x => (point g h (ι₀ v) (ι₀ v) x).re
  have hm : LocallyIntegrable f (dV g) :=
    (Complex.continuous_re.comp (point_continuous g h (ι₀ v) (ι₀ v))).locallyIntegrable
  obtain ⟨c,hc⟩ := s.shift
  let ρ := fun x => φ x+c
  have hk (y : ℝ) : IsCompact (closure {x | ρ x < y}) := by
    simpa only [ρ,lt_sub_iff_add_lt] using s.compact (y-c)
  obtain ⟨χ,a,t,_⟩ := ComplexGeometry.Multiplier.Growth.both (ρ := ρ)
    (s.continuous.add continuous_const) hk hc hm hm
  have d : Damping A (fun x => χ (φ x+c)) := Nadel.damp s a c
  refine ⟨_,d,smooth_l2 g (dampMetric h d) v ?_⟩
  simp only [point_scale_re g h (dampMetric h d),ratio_damp h d]
  exact t

end ANNS.ChapterIII.Ohsawa.ClosedRange

