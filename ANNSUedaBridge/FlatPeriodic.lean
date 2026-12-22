module

public import ANNSUedaBridge.FlatAnchor

/-! # ANNS IV.3.5–9. A uniform bound in all degrees for a torsion character -/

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
variable [Finite I] (t : Good U)

include hu ha t

theorem uniform (h : IsOfFinAddOrder c₀) :
    ∃ K : ℝ,0 < K ∧ ∀ n,(problem B a n).Bound K := by
  obtain ⟨M,m,u⟩ := resonant B hu ha t
  obtain ⟨K,k,v⟩ := direct B hu ha
  obtain ⟨L,l,w⟩ := Overlap.periodic_bound B c₀ (addOrderOf_pos_iff.mpr h)
  refine ⟨max M (L*K),m.trans_le (le_max_left _ _),?_⟩
  intro n g hg
  have b := (problem B a n).target_nonneg g hg
  by_cases e : d₀ n = 0
  · obtain ⟨a,p,q⟩ := u n e g hg
    exact ⟨a,p,q.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) b)⟩
  obtain ⟨f,hf,r⟩ := hg.2
  obtain ⟨d,s⟩ := v n g f hg.1 hf r
  have c : 1 ≤ L * d₀ n := w n (fun z => e ((Overlap.resonance B c₀ n).mpr z))
  refine ⟨f,⟨d,hf,r⟩,?_⟩
  calc
    supNorm U f ≤ L * d₀ n * supNorm U f := le_mul_of_one_le_left (norm_nonneg' d) c
    _ = L * (d₀ n * supNorm U f) := mul_assoc _ _ _
    _ ≤ L * (K * edgeNorm U g) := mul_le_mul_of_nonneg_left s l.le
    _ = L*K * edgeNorm U g := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) b

theorem periodic_exp (h : IsOfFinAddOrder c₀) : Exponential (C B a) := by
  obtain ⟨K,k,u⟩ := uniform B hu ha t h
  exact constants_of_estimate (problem B a) ⟨K,1,k,one_pos,fun n _ => by
    simpa only [one_pow,mul_one] using u n⟩

theorem all_finite (n : ℕ) : (problem B a n).FiniteCost := by
  by_cases e : d₀ n = 0
  · obtain ⟨K,k,u⟩ := resonant B hu ha t
    exact ⟨K,k,u n e⟩
  have h : 0 < d₀ n :=
    lt_of_le_of_ne (Overlap.distances_bound (Overlap.coordinates B).larger c₀ n).1 (Ne.symm e)
  obtain ⟨K,k,u⟩ := at_positive_distance B hu ha
  exact ⟨_,div_pos k h,u n h⟩

theorem lemma_3_5 (n : ℕ) (h : BddAbove (edgeSizes U g)) (e : Overlap.SolvableAt B a n g) :
    ∃ b, BddAbove (sizes U b) ∧ Hol B U b ∧ Overlap.equationAt a n g b ∧
      supNorm U b ≤ 2 * C B a n * edgeNorm U g := by
  obtain ⟨b,⟨u,v,w⟩,z⟩ := (problem B a n).lemma_3_5 (all_finite B hu ha t n) g ⟨h,e⟩
  exact ⟨b,u,v,w,z⟩

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
