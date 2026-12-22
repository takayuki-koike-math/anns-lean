module

public import ANNS.ChapterIII.CurrentCarriedOverlap

/-! # ANNS III.2.146. Finite systems of chart weights around a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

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
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

/-- The vanishing condition used by the compact cohomology quotient. -/
def Carries (T : Forms P k) (K : Set X) :=
  ∀ a : P.Display, Disjoint (a.base : Set X) K → T.val a = 0

theorem Carries.mono {T : Forms P k} (h : Carries T K) (e : K ⊆ J) : Carries T J :=
  fun a ha => h a (ha.mono_right e)

theorem Carries.diff {T : Forms P k} (h : Carries T K) :
    Carries (differential P k T) K :=
  fun a ha => (congrArg (d (currentDirection a.domain)) (h a ha)).trans (map_zero _)

structure Weights (P : Presentation A V r) where
  I : Type
  [enum : Fintype I]
  chart : I → P.Display
  f : I → X → ℂ
  smooth : ∀ i,P.SmoothOn ⊤ (f i)
  S : I → Set X
  compact : ∀ i,IsCompact (S i)
  sub : ∀ i,S i ⊆ (chart i).base
  off : ∀ i,∀ x ∉ S i,f i x = 0

attribute [instance] Weights.enum

namespace Weights
variable (q : Weights P)

def region := interior {x | ∑ i, q.f i x = 1}

theorem sum {x : X} (hx : x ∈ q.region) : ∑ i, q.f i x = 1 := interior_subset hx

def piece (α : P.BaseForm ⊤) (i : q.I) := Hodge.scale α (q.smooth i)

theorem carried (α : P.BaseForm ⊤) (i : q.I) : Carried (q.piece α i) (q.S i) :=
  scale_carried _ _ (q.off i)

def applyTo (T : Forms P k) (α : P.BaseForm ⊤) :=
  ∑ i,localAction T (q.chart i) (read (q.chart i) (q.piece α i))

variable (P) [T2Space X] [SigmaCompactSpace X]

theorem exists_inside (b : A.Pure n) (hk : IsCompact K) (ho : IsOpen J) (e : K ⊆ J) :
    ∃ q : Weights P, K ⊆ q.region ∧ ∀ i,q.S i ⊆ J := by
  let := b.charted
  let := b.real ∞
  let := A.locallyCompact
  obtain ⟨L,hl,hi,he⟩ := exists_compact_between hk ho e
  let U (a : P.Inside ⊤) := (a.val.base : Set X) ∩ J
  have hc : L ⊆ ⋃ a,U a := by
    intro x hx
    obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
    exact mem_iUnion.mpr ⟨a,ha,he hx⟩
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) hl
    (fun a => a.val.base.isOpen.inter ho) hc
  let w : Weights P :=
    { I := Q.Index
      chart := fun i => (Q.chart i).val
      f := fun i x => (Q.weight i x : ℂ)
      smooth := fun i => smooth_weight P b (Q.weight i).contMDiff
      S := fun i => tsupport (Q.weight i)
      compact := Q.compact
      sub := fun i => (Q.subordinate i).trans inter_subset_left
      off := fun i x hx => by rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero] }
  refine ⟨w,hi.trans (interior_mono ?_),fun i => (Q.subordinate i).trans inter_subset_right⟩
  intro x hx
  change ∑ i, (Q.weight i x : ℂ) = 1
  rw [← Complex.ofReal_sum,Q.sum_eq_one x hx,Complex.ofReal_one]

end Weights

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing