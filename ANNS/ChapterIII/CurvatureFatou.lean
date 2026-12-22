module

public import ANNS.ChapterIII.JointChernApproximation

/-! # ANNS III.2.107. Passing the actual Nakano density to the L² section by Fatou's lemma -/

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

def nakanoDensity (u : L2Forms g h p q) (x : X) : ℝ :=
  (⟪sectionOf g h u x,atA g h p q x (sectionOf g h u x)⟫_ℂ).re

theorem nakanoDensity_ae {u : L2Forms g h p q} {f : (x : X) → Fibre g h p q x}
    (hf : Represents g h u f) :
    nakanoDensity g h u =ᵐ[dV g] fun x ↦ (⟪f x,atA g h p q x (f x)⟫_ℂ).re := by
  filter_upwards [(represents_eq_iff g h (sectionOf_rep g h u) hf).mp rfl] with x hx
  rw [nakanoDensity,hx]

theorem nakano_fatou (hb : Bounds g h p q (fun _ ↦ 0))
    {u : L2Forms g h p q} {a : ℕ → Tests P p q}
    (ha : Tendsto (fun i ↦ embed g h p q (a i)) atTop (𝓝 u)) {e : ℕ → ℝ} {C : ℝ}
    (he : Tendsto e atTop (𝓝 C)) (hd : ∀ i, (∫ x,charge g h (a i) x ∂dV g) ≤ e i) :
    Integrable (nakanoDensity g h u) (dV g) ∧ (∫ x,nakanoDensity g h u x ∂dV g) ≤ C := by
  obtain ⟨σ,hσ,hs⟩ := subsequence_ae g h ha (sectionOf_rep g h u)
  refine fatou_limit (fun i ↦ charge_integrable g h (a (σ i))) (fun i x ↦ ?_) ?_
    (fun i ↦ hd (σ i)) (he.comp hσ.tendsto_atTop)
  · simpa only [charge,zero_mul] using bounds_apply g h hb (test_degree (a (σ i))) x
  filter_upwards [hs] with x hx
  have hl := ((atA g h p q x).continuous_of_finiteDimensional.tendsto _).comp hx
  simp only [charge_eq,nakanoDensity]
  exact (Complex.continuous_re.tendsto _).comp (hx.inner hl)

theorem formula_178_joint (hc : g.Complete) (hg : g.Kahler) (hb : Bounds g h p (q+1) (fun _ ↦ 0))
    {u : L2Forms g h p (q+1)} {v : L2Forms g h p (q+2)} {w : L2Forms g h p q}
    (hv : (u,v) ∈ (dolbeault g h p (q+1)).graph)
    (hw : (u,w) ∈ (dolbeault g h p q).adjoint.graph) :
    Integrable (nakanoDensity g h u) (dV g) ∧
      (∫ x,nakanoDensity g h u x ∂dV g) ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  obtain ⟨a,ha,hv',hw'⟩ := simultaneous_dolbeault g h hc hv hw
  exact nakano_fatou g h hb ha ((hv'.norm.pow 2).add (hw'.norm.pow 2))
    (fun i ↦ charge_energy g h hg (a i))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
