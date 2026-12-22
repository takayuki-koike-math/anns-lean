module

public import ANNS.ChapterIII.OhsawaDistributionPrimitive

/-! # ANNS III.2.196. A smooth primitive from approximation in a weighted Hilbert norm. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 685000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open ANNS.NonnegativeCohomology Dolbeault
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)

omit [MeasurableSpace X] [BorelSpace X] in
theorem smooth_of_current (b : A.Pure n) {z : P.Form ⊤ p (q+1)}
    (hz : P.dbar ⊤ p (q+1) z = 0)
    (e : ∃ u, P.currentDbar ⊤ p q u = P.embedForm ⊤ p (q+1) z) :
    ∃ v, P.dbar ⊤ p q v = z := by
  let a : cycles (P.dbar ⊤ p) (q+1) := ⟨z,hz⟩
  let u : cycles (P.currentDbar ⊤ p) (q+1) := ⟨P.embedForm ⊤ p (q+1) z,by
    change P.currentDbar ⊤ p (q+1) (P.embedForm ⊤ p (q+1) z) = 0
    rw [P.embedForm_dbar,hz,map_zero]⟩
  have k : classOf (P.dbar ⊤ p) (fun _ y => P.dbar_square y) (q+1) a = 0 := by
    apply (toCurrents P b p (q+1)).injective
    rw [(toCurrents P b p (q+1)).map_zero,inclusion_eq]
    exact (cycle_eq_zero u).mpr e
  obtain ⟨v,hv⟩ := (show a ∈ (boundary (P.dbar ⊤ p) (fun _ y => P.dbar_square y) q).range
    from (Submodule.Quotient.mk_eq_zero _).mp k)
  exact ⟨v,congrArg Subtype.val hv⟩

theorem smooth_of_approximation (hc : g.Complete) [FiniteDimensional ℂ (Dol P p (q+1))]
    {z : P.Form ⊤ p (q+1)} (hz : P.dbar ⊤ p (q+1) z = 0)
    {v : L2Forms g h p (q+1)}
    (hv : (v,0) ∈ (Hodge.dolbeault g h p (q+1)).graph)
    (he : asDistribution g h p (q+1) v = P.embedForm ⊤ p (q+1) z)
    (e : v ∈ ((embed g h p (q+1)).comp (testD P p q)).range.topologicalClosure) :
    ∃ w, P.dbar ⊤ p q w = z := by
  have : FiniteDimensional ℂ (DolK P p (q+1)) :=
    Module.Finite.equiv (toCurrents P b p (q+1))
  apply smooth_of_current b hz
  rw [← he]
  exact distribution_primitive g h hc hv e

end ANNS.ChapterIII.Ohsawa.ClosedRange

