module

public import ANNS.ChapterIII.CupIntersectionNumber

/-! # ANNS III.2, (202)–(203). Independence and tensor additivity in every slot. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

variable (ht : Triangulable A (2*n)) (h : IsComplexSpace A.object)
    (f : Fin n → Factor A)

/-- The answer depends only on the integral first Chern classes. -/
theorem number_c1 {f' : Fin n → Factor A}
    (e : ∀ i,Picard.c1 h (Line.cl (f i).obj) = Picard.c1 h (Line.cl (f' i).obj)) :
    number g ht f = number g ht f' :=
  number_congr g ht f fun i => cl_congr h _ _ (e i)

theorem number_add (i : Fin n) {u v w : Factor A}
    (e : ChernProduct.cl w = ChernProduct.cl u + ChernProduct.cl v) :
    number g ht (update f i w) =
      number g ht (update f i u) + number g ht (update f i v) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let σ := Equiv.swap (0 : Fin (n+1)) i
    let r := List.ofFn (fun j : Fin n => f (σ j.succ))
    have hv (t : Factor A) : List.ofFn (update f i t ∘ σ) = t :: r := by
      have hs : σ 0 = i := Equiv.swap_apply_left _ _
      rw [List.ofFn_succ,Function.comp_apply,hs,update_self]
      congr 1
      apply congrArg List.ofFn
      funext j
      exact update_of_ne (fun hh => Fin.succ_ne_zero j (σ.injective (hh.trans hs.symm))) _ _
    rw [← number_perm g ht (update f i w) σ,← number_perm g ht (update f i u) σ,
      ← number_perm g ht (update f i v) σ]
    apply Int.cast_injective (α:=ℂ)
    simp only [Int.cast_add,cast_number,topNumber,hv]
    exact (ChernProduct.Trace.manifold g).head_add r e

include h in
theorem number_tensor (i : Fin n) (u v : Factor A)
    (m : (Line.tensor u.obj v.obj).data.Metric) :
    number g ht (update f i ⟨Line.tensor u.obj v.obj,m⟩) =
      number g ht (update f i u) + number g ht (update f i v) :=
  number_add g ht f i (cl_tensor h u v m)


end ANNS.ChapterIII.IntersectionCup
