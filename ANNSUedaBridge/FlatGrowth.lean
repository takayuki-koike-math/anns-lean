module

public import ANNSUedaBridge.FlatPrimitive

/-! # ANNS IV.3.5–9. The uniform distance bound of Remark IV.3.8 -/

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

include hu ha

theorem at_positive_distance :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < d₀ n →
      (problem B a n).Bound (K / d₀ n) := by
  obtain ⟨K,k,t⟩ := direct B hu ha
  refine ⟨K,k,?_⟩
  rintro n ed g ⟨hg,f,hf,e⟩
  obtain ⟨p,v⟩ := t n g f hg hf e
  refine ⟨f,⟨p,hf,e⟩,?_⟩
  change supNorm U f ≤ K / d₀ n * edgeNorm U g
  rwa [div_mul_eq_mul_div,le_div_iff₀' ed]

variable (o : ¬ IsOfFinAddOrder (classOf hu a ha))
include o

theorem bound_by_distance :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      (problem B a n).Bound (K / d₀ n) ∧ C B a n ≤ max 1 (K / d₀ n) := by
  obtain ⟨K,k,t⟩ := at_positive_distance B hu ha
  refine ⟨K,k,fun n hn => ?_⟩
  have e := (Overlap.sequence_data B o).pos n hn
  exact ⟨t n e,(problem B a n).bound_C (div_pos k e).le (t n e)⟩

theorem finite (n : ℕ) (hn : 1 ≤ n) : (problem B a n).FiniteCost := by
  obtain ⟨K,k,t⟩ := bound_by_distance B hu ha o
  exact ⟨_,div_pos k ((Overlap.sequence_data B o).pos n hn),(t n hn).1⟩

theorem estimate (e : 0 < Overlap.approximation B c₀) :
    UniformEstimate (problem B a) := by
  obtain ⟨b,f,hb⟩ := exists_between e
  obtain ⟨c,t,w⟩ := (Overlap.sequence_data B o).lower f hb
  obtain ⟨K,k,l⟩ := bound_by_distance B hu ha o
  refine ⟨K/c,b⁻¹,div_pos k t,inv_pos.mpr f,fun n hn g hg => ?_⟩
  obtain ⟨x,hx,q⟩ := (l n hn).1 g hg
  refine ⟨x,hx,q.trans (mul_le_mul_of_nonneg_right ?_ ((problem B a n).target_nonneg g hg))⟩
  rw [inv_pow,← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_left k.le (mul_pos t (pow_pos f n)) (w n hn)

theorem exponential (e : 0 < Overlap.approximation B c₀) :
    Exponential (C B a) :=
  constants_of_estimate _ (estimate B hu ha o e)

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
