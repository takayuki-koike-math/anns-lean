module

public import ANNS.ChapterIII.ChartLogarithm

/-! # ANNS III.2.139–140. Logarithms of local holomorphic equations in arbitrary charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}


def RegularOn (Ω : Opens (H n)) (f : H n → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Ω ∧ ∀ z ∈ Ω, ∃ᶠ w in 𝓝 z, f w ≠ 0

namespace RegularOn
variable (hf : RegularOn Ω f)
include hf

theorem dense {z : H n} (hz : z ∈ Ω) :
    z ∈ closure {w | Poles.single (f w) ≠ ⊥} := by
  rw [mem_closure_iff_frequently]
  apply (hf.2 z hz).mono
  intro w hw
  change Poles.single (f w) ≠ ⊥
  rw [Poles.single,ite_eq_right hw]
  exact WithBot.coe_ne_bot

theorem ae_ne : ∀ᵐ z ∂volume.restrict (Ω : Set (H n)), f z ≠ 0 := by
  apply ae_from_local
  intro z hz
  obtain ⟨V,hV,_,hv,_⟩ :=
    (log_psh Ω.isOpen hf.1).local_ball volume Ω.isOpen hz (hf.dense hz)
  refine ⟨V,hV,hv.mono ?_⟩
  intro w hw he
  change Poles.single (f w) ≠ ⊥ at hw
  simp [Poles.single,he] at hw

theorem log_L1 : LocallyIntegrableOn (realLog f) Ω volume := by
  have he : realLog f = realValue (Poles.single ∘ f) := by
    funext z
    by_cases h : f z = 0 <;> simp [realLog,realValue,Poles.single,h]
  rw [he]
  intro z hz
  obtain ⟨V,hV,_,_,hv⟩ :=
    (log_psh Ω.isOpen hf.1).local_ball volume Ω.isOpen hz (hf.dense hz)
  exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hv⟩

theorem represents : RepOn Ω (realLog f) (Poles.single ∘ f) := by
  refine ⟨log_psh Ω.isOpen hf.1,?_⟩
  filter_upwards [hf.ae_ne] with z hz
  change Poles.single (f z) = ↑(realLog f z)
  simp only [Poles.single,ite_eq_right hz,realLog]

end RegularOn

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
