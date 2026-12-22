module

public import ANNSUedaBridge.AffineCurve
public import ANNS.ChapterIII.SerreCompactFiniteness
public import ANNS.ChapterIII.StrongCompleteStein
public import ANNS.ChapterIII.PshAtlasJoint
public import ANNS.ChapterIII.ExhaustionLevels

/-! # ANNS V.4.10. Topology of the total space and Steinness from the strict exhaustion. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open AnalyticGeometry

theorem Bundle.hausdorff (D : Bundle A B J) [T2Space X] : T2Space Y := by
  constructor
  intro z w h
  by_cases e : D.π z = D.π w
  · obtain ⟨i,hi⟩ := D.covers (D.π z)
    have hz : z ∈ (D.chart i).source := by rw [D.source];exact hi
    have hw : w ∈ (D.chart i).source := by rw [D.source,mem_preimage,← e];exact hi
    obtain ⟨U,V,a,b,c,d,k⟩ := t2_separation (fun t => h ((D.chart i).injOn hz hw t))
    exact ⟨_,_,(D.chart i).isOpen_inter_preimage a,(D.chart i).isOpen_inter_preimage b,
      ⟨hz,c⟩,⟨hw,d⟩,(k.preimage (D.chart i)).mono inter_subset_right inter_subset_right⟩
  obtain ⟨U,V,a,b,c,d,k⟩ := t2_separation e
  exact ⟨_,_,a.preimage D.reg.continuous,b.preimage D.reg.continuous,c,d,k.preimage _⟩

theorem Bundle.countable (D : Bundle A B J) [CompactSpace X] :
    SecondCountableTopology Y := by
  let := Serre.compact_countable A
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover (fun i => (D.U i : Set X))
    (fun i => (D.U i).isOpen) (fun x _ => mem_iUnion.mpr (D.covers x))
  have : ∀ i : s, SecondCountableTopology (D.chart i.val).source :=
    fun i => (D.chart i.val).toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := fun i : s => (D.chart i.val).source)
    (fun i => (D.chart i.val).open_source)
  apply eq_univ_of_forall
  intro y
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (h (mem_univ (D.π y)))
  refine mem_iUnion.mpr ⟨⟨i,hi⟩,?_⟩
  rw [D.source]
  exact he

theorem StrictExhaustion.stein [T2Space X] [CompactSpace X] {D : Bundle A B J}
    {f : Y → ℝ} (h : StrictExhaustion D f) : SteinSpace B.object := by
  let := D.hausdorff
  let := D.countable
  have hc : B.RealCOn 2 f univ := fun y hy =>
    (show ContDiffAt ℝ ∞ (f ∘ (B.chart y).e.symm) ((B.chart y).e y) from h.global y hy).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  exact Exhaustion.stein_of_strict (example_2_31_i B.manifold) (v := f) h.continuous
    (Exhaustion.exhausts_of_le (X := Y) h.proper) ((space_Ck_strict isOpen_univ).mpr ⟨hc,h.strict⟩)

/-- V.4.10(iii), dim M = 1. The proof uses neither a Levi estimate
postulate nor a Steinness hypothesis on the total space. -/
theorem theorem_4_10_iii_curve [ConnectedSpace X] [T2Space X] [CompactSpace X]
    {b : A.Pure 1} (g : Fundamental.Metric b) (hg : g.Kahler)
    {D : Bundle A B J} (hn : ¬ D.HasSection) :
    (∃ f : Y → ℝ, StrictExhaustion D f) ∧ SteinSpace B.object := by
  obtain ⟨p⟩ := D.gauge g hg
  obtain ⟨f,hf,_⟩ := p.curve b hn
  exact ⟨⟨f,hf⟩,hf.stein⟩

end
end ANNS.ChapterV.Affine
