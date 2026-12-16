module

public import Oka.CutDetection
public import Oka.CutScalarPull

/-! Passing to the limit in relations between sections by lifting coefficient differences to entire functions on a local embedding. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
namespace Place
variable (D : Place A W) (p : W) (i : W ≤ U) (s : I → Sec M U)

open scoped Entire Charts


theorem pass {a : Row A.R I W} {b : ℕ → Row A.R I W}
    (hb : ∀ n, lin s i (b n) = 0)
    (hx : ∀ r, ∃ x : ℕ → Entire.E D.V, Tendsto x atTop (𝓝 0) ∧
      ∀ n (z : W), Entire.val (x n) (D.j z) = A.ev z (a r - b n r)) :
    ∃ (L : Opens X) (l : L ≤ W), p.val ∈ L ∧ lin s (l.trans i) (cut l a) = 0 := by
  choose u hu using fun r => D.ext (a r)
  choose x hz he using hx
  apply D.detect p i s (a := u) hu
  apply Entire.limit _ _ hz
  intro n
  apply D.belongs p i s _ (hb n)
  intro r z
  change (Entire.algebra D.V).ev _ (_ - _) = _
  rw [map_sub]
  change Entire.val _ _ - Entire.val _ _ = _
  rw [hu,he,map_sub,sub_sub_cancel]


def trace : Trace A W (Entire.algebra D.V) (Entire.Region D.V) :=
  ⟨Entire.point ∘ D.j,fun a => D.pull le_rfl (Entire.val a) (fun _ => Entire.analytic _ _)⟩

theorem onto : Function.Surjective D.trace.map := D.trace.surj D.ext

include D in
theorem lift [Charts.Context A] {y : ℕ → Coeff A.R W} (h : Tendsto y atTop (𝓝 0)) :
    ∃ x : ℕ → Entire.E D.V, Tendsto x atTop (𝓝 0) ∧
      ∀ n (z : W), Entire.val (x n) (D.j z) = A.ev z (y n) := by
  let bm := Poly.smooth (Entire.domain D.V)
  obtain ⟨x,hx,e⟩ := Space.lift_zero (D.trace.cont bm) D.onto h
  exact ⟨x,hx,fun n z => (D.trace.ev z _).symm.trans (congrArg _ (e n))⟩

end Place

end Oka.Grauert.Cut
