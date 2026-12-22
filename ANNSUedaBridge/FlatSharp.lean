module

public import ANNSUedaBridge.FlatGrowth

/-! # ANNS IV.3.5–9. Equation (244) attains an exact primitive cost for (289) -/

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

omit [CompactSpace X] [ConnectedSpace X] [T2Space X] in
theorem unit_exact (n : ℕ) (hn : 1 ≤ n) :
    difference a n 1 ∈ (problem B a n).exactSet := by
  refine ⟨?_,primitive a n 1,primitive_hol B a n 1,(formula_244 hu ha o hn).2.2.1⟩
  apply bounded_sizes zero_le_one
  intro i x hx
  exact (difference_bound a n 1 hx.1 hx.2).trans_eq abs_one

omit [T2Space X] in
theorem unit_cost (n : ℕ) (hn : 1 ≤ n) :
    (problem B a n).price (difference a n 1) = (error a n)⁻¹ := by
  obtain ⟨e,_,r,z⟩ := formula_244 hu ha o hn
  have u : ∀ i x, x ∈ U i → ‖primitive a n 1 i x‖ ≤ (error a n)⁻¹ :=
    fun i x _ => (z i x).le
  have s := (inv_pos.mpr e).le
  have v : (problem B a n).primitive (difference a n 1) (primitive a n 1) :=
    ⟨bounded_sizes s u,primitive_hol B a n 1,r⟩
  refine ((Problem.price_le _ v).trans (sup_le_bound s u)).antisymm ?_
  refine le_csInf ⟨_,(problem B a n).cost_mem v⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)
  have w := norm_le_sup hf.1 hi
  have j := Sharp.unique hu ha o hn hf.2.1 hf.2.2 i x hi
  rw [j,z] at w
  exact w

theorem inverse_error_le (n : ℕ) (hn : 1 ≤ n) :
    (error a n)⁻¹ ≤ C B a n := by
  have r := (problem B a n).price_all (finite B hu ha o n hn) (unit_exact B hu ha o n hn)
  change (problem B a n).price _ ≤ C B a n * edgeNorm U _ at r
  rwa [unit_cost B hu ha o n hn,(formula_244 hu ha o hn).2.1,mul_one] at r

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
