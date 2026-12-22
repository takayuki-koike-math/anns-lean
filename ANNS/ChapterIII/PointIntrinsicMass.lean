module

public import ANNS.ChapterIII.PointLocalMass
public import ANNS.ChapterIII.ChernIntersectionProduct

/-! # ANNS III.2.142, (198)–(199). The intrinsic integral of a simple point equals one -/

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

open AnalyticGeometry AnalyticGeometry.Principal Integration.Source
variable [T2Space X] [SecondCountableTopology X]
    (b : A.Pure 1) (D : Weil.Divisor A.object) (q : X)
    (u : DivisorMetric.Adapted D)

variable [CompactSpace X]

omit [SecondCountableTopology X] in
theorem closed_cover {d : A.Pure n} (L : Presentation A V 1)
    (a : X → L.Display) (ha : ∀ x,x ∈ (a x).base) :
    ∃ w : Pairing.Weights L, univ ⊆ w.region ∧ ∀ i,∃ x,w.chart i = a x := by
  let := d.charted
  let := d.real ∞
  let := A.locallyCompact
  have hc : (univ : Set X) ⊆ ⋃ x,((a x).base : Set X) :=
    fun x _ => mem_iUnion.mpr ⟨x,ha x⟩
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) isCompact_univ
    (fun x => (a x).base.isOpen) hc
  let w : Pairing.Weights L :=
    { I := Q.Index
      chart := fun i => a (Q.chart i)
      f := fun i x => (Q.weight i x : ℂ)
      smooth := fun i => smooth_weight L d (Q.weight i).contMDiff
      S := fun i => tsupport (Q.weight i)
      compact := Q.compact
      sub := Q.subordinate
      off := fun i x hx => by rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero] }
  refine ⟨w,?_,fun i => ⟨Q.chart i,rfl⟩⟩
  apply interior_maximal _ isOpen_univ
  intro x hx
  change ∑ i, (Q.weight i x : ℂ) = 1
  rw [← Complex.ofReal_sum,Q.sum_eq_one x hx,Complex.ofReal_one]

theorem mass_one (P : Weil.Component A.object)
    (ht : intrinsicD (single P) ∈ Compact.distClosed (divisorBundle (single P)).data 2) :
    CompactSupport.integrate (single P) b ht
      (inFrames _ (ChernProduct.unitForm A)) = 1 := by
  obtain ⟨x,hx⟩ := P.nonempty
  let D := single P
  let L := (divisorBundle D).data
  choose t e using fun y => DivisorMetric.covers D b y
  obtain ⟨w,hw,he⟩ := closed_cover (d:=b) L (fun y => adaptedWindow D b y (t y)) e
  let T := (intrinsicD D).val
  have hT : Carries T univ := by
    obtain ⟨S,_,hs⟩ := (show T ∈ Compact.dist L 2 from ht)
    exact Carries.mono (K:=S) (T:=T) hs (subset_univ _)
  let α := inFrames L (ChernProduct.unitForm A)
  rw [CompactSupport.integrate,pair_eq b T _ hT isCompact_univ w hw α,
    pow_one,Weights.applyTo,Finset.mul_sum]
  refine Eq.trans ?_ (w.sum (hw (mem_univ (x:X))))
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p,hp⟩ := he i
  have hs := w.sub i
  rw [hp] at hs ⊢
  exact at_local b p P hx (t p) (w.smooth i) (w.compact i) hs (w.off i)


end ANNS.ChapterIII.ComplexGeometry.CurveMass