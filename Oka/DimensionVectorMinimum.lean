module

public import Oka.DimensionVectorWeight

/-! A weighted local minimum is equivalent to simultaneous local constancy wherever the weight is positive. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}

variable (c : ℕ → ℕ) (e : ∀ y, ∃ m, Ends (h y) m)
variable (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

include e t

theorem minimum (p : Y) :
    (∀ᶠ y in 𝓝 p, weighted c (h p) ≤ weighted c (h y)) ↔
      ∀ᶠ y in 𝓝 p, ∀ i, 0 < c i → h y i = h p i := by
  obtain ⟨m,w⟩ := e p
  exact eventually_congr ((t p).mono fun _ hy => weighted_min c w hy)

theorem separate (p : Y) :
    (∀ᶠ y in 𝓝 p, ∀ i, 0 < c i → h y i = h p i) ↔
      ∀ i, 0 < c i → ∀ᶠ y in 𝓝 p, h y i = h p i := by
  refine ⟨fun r i hi => r.mono fun _ h => h i hi,fun r => ?_⟩
  obtain ⟨m,w⟩ := e p
  have a (i : Fin m) : ∀ᶠ y in 𝓝 p, 0 < c i.val → h y i.val = h p i.val := by
    by_cases hi : 0 < c i.val
    · exact (r _ hi).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ a => (hi a).elim
  filter_upwards [t p,Filter.eventually_all.mpr a] with y hy k i hi
  by_cases l : i < m
  · exact k ⟨i,l⟩ hi
  · exact (w.mono hy i (le_of_not_gt l)).trans (w i (le_of_not_gt l)).symm

variable (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
include j

theorem weighted_jump (k : ℕ) : AnalyticSubset B {y | k ≤ weighted c (h y)} :=
  analytic j e t (fun _ y hxy hx => le_trans hx (weighted_le c (e y).choose_spec hxy))

theorem upper : UpperSemicontinuous (fun y => weighted c (h y)) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun k => ?_
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_le] using
    (weighted_jump c e t j k).closed.isOpen_compl
end Oka.Grauert.DimensionVector
