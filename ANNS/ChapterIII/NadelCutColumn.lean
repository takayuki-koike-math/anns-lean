module

public import ANNS.ChapterIII.NadelReconstruction
public import ANNS.ChapterIII.CurrentCoefficientGluing

/-! # ANNS III.2.135. Restricting regular currents to smaller displays -/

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


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem restrict_density {G : H m → ℂ} {Ω Δ : Opens (H m)} (e : Δ ≤ Ω)
    (hG : LocallyIntegrableOn G Ω MeasureTheory.volume) :
    restrictScalar e (regular MeasureTheory.volume Ω G) =
      regular MeasureTheory.volume Δ G := by
  apply ContinuousLinearMap.ext
  intro ψ
  change regular _ _ _ (TestFunction.monoCLM ℂ ψ) = _
  rw [regular_apply _ hG,regular_apply _ (hG.mono_set e),PotentialCurrent.extend_eq e]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem regular_on {G F : H m → ℂ} {Ω : Opens (H m)}
    (hG : LocallyIntegrableOn G Ω MeasureTheory.volume)
    (hF : LocallyIntegrableOn F Ω MeasureTheory.volume) (he : EqOn G F Ω) :
    regular MeasureTheory.volume Ω G = regular MeasureTheory.volume Ω F := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [regular_apply _ hG,regular_apply _ hF]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ω
  · rw [he hz]
  rw [ψ.zero_on_compl hz,Pi.zero_apply,mul_zero,mul_zero]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem column_eq {T : P.CurrentForm U p q} {T' : P.CurrentForm R p q}
    (i : d.base ≤ U) (j : d.base ≤ R)
    (he : T.val ⟨d,i⟩ = T'.val ⟨d,j⟩) :
    P.restrictCurrent p q i T = P.restrictCurrent p q j T' := by
  apply CurrentForm.ext
  intro b hb l
  change T.val ⟨b,hb.trans i⟩ l = T'.val ⟨b,hb.trans j⟩ l
  rw [T.change b d _ i hb,T'.change b d _ j hb,he]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem cut_coeff {T : P.CurrentForm U p q} (hd : d.base ≤ U) (V : Opens X)
    (i : Slot d.dim 1 p q) :
    readCoeff i.2.1 i.2.2 (T.val ⟨d.cut V,(d.cut_le V).trans hd⟩ i.1) =
    restrictScalar (d.cut_domain_le V) (readCoeff i.2.1 i.2.2 (T.val ⟨d,hd⟩ i.1)) := by
  rw [T.change _ d _ hd (d.cut_le V),d.transformCurrent_cut]
  exact restrict_coeff _ _ _ _


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
