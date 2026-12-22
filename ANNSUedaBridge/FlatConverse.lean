module

public import ANNSUedaBridge.FlatSharp

/-! # ANNS IV.3.5–9. Detecting the exponential threshold by the sharp cochains -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace Best.Flat
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open UedaEstimate UedaEstimate.Cech
open ComplexGeometry Sharp
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable {a : Edges U Torus} {f : I → X → ℂ} {g : I → I → X → ℂ} {n : ℕ}
variable (B : Atlas X)
variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a)
local notation "c₀" => classOf hu a ha
local notation "d₀" => Overlap.distanceSequence B c₀
variable (o : ¬ IsOfFinAddOrder (classOf hu a ha))
include hu ha o

variable [Finite I] (t : Good U)
include t

theorem lower_distance :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → (K * d₀ n)⁻¹ ≤ C B a n := by
  obtain ⟨K,k,v⟩ := upper_comparison hu ha B t
  refine ⟨K,k,fun n hn => le_trans ?_ (inverse_error_le B hu ha o n hn)⟩
  simpa only [one_div] using one_div_le_one_div_of_le ((errors hu ha o).pos n hn) (v n)

theorem positive_of_growth (h : Exponential (C B a)) :
    0 < Overlap.approximation B c₀ := by
  obtain ⟨K,b,k,p,g⟩ := h
  rw [← error_rate hu ha o B t]
  refine (inv_pos.mpr p).trans_le
    ((errors hu ha o).lower_le (inv_pos.mpr k) (inv_pos.mpr p) ?_)
  intro n hn
  have e := (inverse_error_le B hu ha o n hn).trans (g n hn)
  rw [inv_pow,← mul_inv]
  exact (inv_le_comm₀ (mul_pos k (pow_pos p n)) ((errors hu ha o).pos n hn)).mpr e

theorem exponential_iff :
    Exponential (C B a) ↔ 0 < Overlap.approximation B c₀ :=
  ⟨positive_of_growth B hu ha o t,exponential B hu ha o⟩

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
