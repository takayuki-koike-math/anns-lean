module

public import Oka.TraceChartEquations

/-! Taking all products of generators commutes with restriction of the ideal family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {I : Type}

variable {W : Equations S p (P p)}

theorem powers (D : Thickening S B) (w : Fits W) (n : ℕ) :
    (fun y : W.U => germIdeal y (mixed W.list n)) = inside W.U (power D P n) := by
  apply (inside_iff W.U).mpr
  intro y
  let _ := StalkRing.ring D y.val
  let _ := StalkRing.ring (openThick D W.U) y
  change Ideal.map (StalkRing.fromOpen S W.U y) (germIdeal y (mixed W.list n)) =
    (P y.val)^n
  rw [germIdeal_power y (openThick D W.U),Ideal.map_pow,
    show germIdeal y W.list = inside W.U P y from congrFun w y,inside_map]

theorem list_at (W : Equations S p (P p)) (n : ℕ) (D : Thickening S B) :
    germIdeal W.x (mixed W.list n) = inside W.U (power D P n) W.x := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.ring (openThick D W.U) W.x
  let e := StalkRing.fromOpen S W.U W.x
  have k : Ideal.map e (germIdeal W.x (mixed W.list n)) = power D P n p := by
    rw [germIdeal_power W.x (openThick D W.U),Ideal.map_pow]
    exact congrArg (fun I : Ideal (stalk S p) => I^n) W.eq
  ext a
  change a ∈ _ ↔ e a ∈ power D P n p
  rw [← k,Ideal.mem_map_iff_of_surjective e e.surjective]
  exact ⟨fun h => ⟨a,h,rfl⟩,by rintro ⟨b,hb,t⟩; exact e.injective t ▸ hb⟩
end Oka.Grauert.TraceChart
