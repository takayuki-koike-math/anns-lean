module

public import Oka.FibreLevelsCohomology

/-! All changes in the dimension sequence near a point are sums of nonnegative contributions in consecutive degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {c : ℂ →+* Coeff S ⊤} {h : ℕ → Y → ℕ}
variable (r : ∀ p, Calculates D c h p) (hr : Coherent S (SheafOfModules.unit S))
variable (z : IsLocallyConstant (Perfect.euler h))

/-- The jump in the alternating sum starting in degree i. -/
def gap (h : ℕ → Y → ℕ) (p y : Y) (i : ℕ) : ℕ :=
  (Perfect.alternating h i p - Perfect.alternating h i y).toNat

/-- A drop in consecutive degrees is counted at their common index. -/
structure Pattern (v w g : ℕ → ℕ) : Prop where
  initial : g 0 = 0
  eq : ∀ i, v i = w i + g i + g (i+1)

include r hr

theorem simultaneous (p : Y) :
    ∀ᶠ y in 𝓝 p, ∀ i, (gap h p y i : ℤ) =
      Perfect.alternating h i p - Perfect.alternating h i y := by
  obtain ⟨m,t⟩ := (r p).bound
  have z (i : Fin m) := Perfect.alternating_near r hr i.val p
  filter_upwards [t,eventually_all.mpr z] with y hy le i
  apply Int.toNat_of_nonneg
  apply sub_nonneg.mpr
  by_cases l : i < m
  · exact le ⟨i,l⟩
  · have a : ∀ j ≥ i, h j y = 0 := fun j t => hy j ((le_of_not_gt l).trans t)
    have b : ∀ j ≥ i, h j p = 0 := fun j k => t.self_of_nhds j ((le_of_not_gt l).trans k)
    rw [Perfect.alternating_zero a,Perfect.alternating_zero b]

include z in
theorem near (p : Y) :
    ∀ᶠ y in 𝓝 p, Pattern (fun i => h i p) (fun i => h i y) (gap h p y) := by
  filter_upwards [simultaneous r hr p,(IsLocallyConstant.iff_eventually_eq _).mp z p] with y v e
  constructor
  · change Perfect.alternating h 0 y = Perfect.alternating h 0 p at e
    rw [gap,e,sub_self,Int.toNat_zero]
  intro i
  have x := (r p).step i
  have w := (r y).step i
  have a := v i
  have b := v (i+1)
  omega
end Oka.Grauert.PairedJump
