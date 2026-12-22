module

public import ANNS.ChapterIII.VolumeOverlap

/-! # ANNS III.2.105. Existence and uniqueness of the volume measure, including the empty manifold -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace HodgeVolume

open MeasureTheory TopologicalSpace Atlas Atlas.Pure HolBundle.Presentation
open scoped ENNReal

variable {A : Atlas X} {b : A.Pure n}
    {c : OpenPartialHomeomorph X (H m)} {d : OpenPartialHomeomorph X (H k)}
    {S T : Set X} {x : X} (g : Fundamental.Metric b)

variable [MeasurableSpace X] [BorelSpace X]

/-- Intrinsic specification by (140) on every admitted chart. -/
def IsVolume (μ : Measure X) : Prop :=
  ∀ {k : ℕ} {d : OpenPartialHomeomorph X (H k)}, A.Admits ⟨k,d⟩ →
    ∀ {s : Set X}, MeasurableSet s → s ⊆ d.source → μ s = patch g d s

theorem IsVolume.restrict_eq {g : Fundamental.Metric b} {μ : Measure X} (hμ : IsVolume g μ)
    (hc : A.Admits ⟨m,c⟩) : μ.restrict c.source = patch g c := by
  ext s hs
  rw [Measure.restrict_apply hs,hμ hc (hs.inter c.open_source.measurableSet) inter_subset_right,
    patch_apply _ _ (hs.inter c.open_source.measurableSet),patch_apply _ _ hs,inter_assoc,inter_self]

variable [SigmaCompactSpace X]

theorem volume_existsUnique : ∃! μ, IsVolume g μ := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨0,fun {_ _} _ {s} _ _ ↦ ?_,fun μ _ ↦ ?_⟩
    · rw [eq_empty_of_isEmpty s,measure_empty,measure_empty]
    · ext s _
      rw [eq_empty_of_isEmpty s,measure_empty,measure_empty]
  | inr h =>
    obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover
      (fun x ↦ (b.coord x).source) (fun x ↦ (b.coord x).open_source)
      (fun x _ ↦ mem_iUnion.mpr ⟨x,b.mem x⟩)
    let s : ℕ → Set X := fun i ↦ (b.coord (f i)).source
    have hs : ∀ i, MeasurableSet (s i) := fun i ↦ (b.coord (f i)).open_source.measurableSet
    have hp (ν : Measure X) : Measure.sum (fun i ↦ ν.restrict (disjointed s i)) = ν := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed s) (MeasurableSet.disjointed hs),
        iUnion_disjointed,show ⋃ i,s i = univ from eq_univ_of_univ_subset hf,Measure.restrict_univ]
    let μ := Measure.sum (fun i ↦ (patch g (b.coord (f i))).restrict (disjointed s i))
    refine ⟨μ,?_,?_⟩
    · intro k d hd T ht he
      rw [← hp (patch g d),Measure.sum_apply _ ht]
      rw [Measure.sum_apply _ ht]
      apply tsum_congr
      intro i
      rw [Measure.restrict_apply ht,Measure.restrict_apply ht]
      exact patch_compatible g (b.admitted (f i)) hd (ht.inter (MeasurableSet.disjointed hs i))
        (inter_subset_right.trans (disjointed_subset s i)) (inter_subset_left.trans he)
    · intro ν hν
      rw [← hp ν]
      unfold μ
      congr 1
      funext i
      ext T ht
      rw [Measure.restrict_apply ht,Measure.restrict_apply ht]
      exact hν (b.admitted (f i)) (ht.inter (MeasurableSet.disjointed hs i))
        (inter_subset_right.trans (disjointed_subset s i))

def dV : Measure X := (volume_existsUnique g).choose

theorem dV_spec : IsVolume g (dV g) := (volume_existsUnique g).choose_spec.1

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
