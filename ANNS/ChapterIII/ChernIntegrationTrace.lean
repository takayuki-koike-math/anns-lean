module

public import ANNS.ChapterIII.ChernProductForms

/-! # ANNS III.2.146, (202)–(204). Integrating scalar forms on the ambient manifold and on a cycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.ChernProduct

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}


open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory AnalyticGeometry
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

def plus (α β : ScalarForm A) : ScalarForm A where
  val a := α.val a + β.val a
  change a b ha hb e := by
    rw [map_add,← α.change a b ha hb e,← β.change a b ha hb e]

/-- The two operations used when changing curvature representatives. -/
structure Trace (A : Atlas X) where
  eval : ScalarForm A → ℂ
  add : ∀ α β,eval (plus α β) = eval α + eval β
  stokes : ∀ (α : ScalarForm A),eval α.exterior = 0

namespace Trace

theorem value_plus {b : A.Pure n} (G : Fundamental.Metric b)
    (α β : ScalarForm A) (x : X) :
    Hodge.value G (plus α β) x = Hodge.value G α x + Hodge.value G β x := by
  obtain ⟨a,h⟩ := Hodge.inside (line A) (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  simp only [Hodge.value_eq G _ a h,Hodge.localDensity,Hodge.quotient,plus,map_add,add_div]

variable [T2Space X] [SigmaCompactSpace X]

def manifold [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {b : A.Pure n} (G : Fundamental.Metric b) : Trace A where
  eval α := Hodge.integral G α
  add α β := by
    have h (γ : ScalarForm A) : Hodge.Carried γ univ := fun _ _ _ h => (h trivial).elim
    unfold Hodge.integral
    simp_rw [value_plus]
    exact integral_add (Hodge.Carried.integrable G (h α) isCompact_univ)
      (Hodge.Carried.integrable G (h β) isCompact_univ)
  stokes α := Hodge.stokes G α (fun _ _ _ h => (h trivial).elim) isCompact_univ

theorem kill_exterior (b : A.Pure n) (T : Closed P k) (ht : T.val ∈ Compact.dist P k)
    (α : P.BaseForm ⊤) : Pairing.pair b T.val ht α.exterior = 0 := by
  have h := Pairing.stokes b T.val ht α
  have he : differential P k T.val = 0 := T.property
  have eq := pair_eq_of_eq b (hs := Compact.dist_d P ht)
    (ht := (Compact.dist P (k+1)).zero_mem) he α
  have hz : Pairing.pair b (P := P) (k := k+1) 0 (Compact.dist P (k+1)).zero_mem α = 0 := by
    rw [Pairing.pair]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
    intro i _
    simp only [localAction,LinearMap.comp_apply,Submodule.coe_zero,Pi.zero_apply,map_zero,
      LinearMap.zero_apply]
  exact (mul_eq_zero.mp (h.symm.trans (eq.trans hz))).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

def ofCurrent (b : A.Pure n) (T : Closed P k) (ht : T.val ∈ Compact.dist P k) : Trace A where
  eval α := Pairing.pair b T.val ht (inFrames P α)
  add α β := by
    unfold Pairing.pair Weights.applyTo
    rw [← mul_add,← Finset.sum_add_distrib]
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_add]
    apply congrArg (localAction _ _)
    exact mul_add _ _ _
  stokes α := kill_exterior b T ht (inFrames P α)

end Trace

end ANNS.ChapterIII.ComplexGeometry.ChernProduct