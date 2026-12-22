module

public import ANNS.ChapterIII.DivisorReadsFull
public import ANNS.ChapterIII.CurveAmbientForm
public import ANNS.ChapterIII.CompactDivisorIntegral

/-! # ANNS III.2.139, (195), (201). Partitions adapted to both signs of a divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry AnalyticGeometry.Integration.DivisorCurrent Source
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext
variable [T2Space X] [SecondCountableTopology X]
    (D : Weil.Divisor A.object) (b : A.Pure n)

/-- Choose a partition adapted simultaneously to the positive and negative
Cartier equations, normalized on a neighborhood of the prescribed compact set. -/
theorem adapted_weights {J : Set X} (hk : IsCompact J) :
    ∃ w : Pairing.Weights (divisorBundle D).data,J ⊆ w.region ∧
      ∀ i,∃ (q : X) (u : DivisorMetric.Adapted D),w.chart i = adaptedWindow D b q u := by
  let := b.charted
  let := b.real ∞
  let := A.locallyCompact
  obtain ⟨L,hl,hi,_⟩ := exists_compact_between hk isOpen_univ (subset_univ _)
  choose u hu using DivisorMetric.covers D b
  let d (x : X) := adaptedWindow D b x (u x)
  have hc : L ⊆ ⋃ x,(↑(d x).base : Set X) := fun x _ => mem_iUnion.mpr ⟨x,hu x⟩
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) hl
    (fun x => (d x).base.isOpen) hc
  let w : Pairing.Weights (divisorBundle D).data :=
    { I := Q.Index
      chart := fun i => d (Q.chart i)
      f := fun i x => (Q.weight i x : ℂ)
      smooth := fun i => smooth_weight _ b (Q.weight i).contMDiff
      S := fun i => tsupport (Q.weight i)
      compact := Q.compact
      sub := Q.subordinate
      off := fun i x hx => by rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero] }
  refine ⟨w,hi.trans (interior_mono ?_),fun i => ⟨_,_,rfl⟩⟩
  intro x hx
  change ∑ i, (Q.weight i x : ℂ) = 1
  rw [← Complex.ofReal_sum,Q.sum_eq_one x hx,Complex.ofReal_one]


end ANNS.ChapterIII.ComplexGeometry.CurveMass