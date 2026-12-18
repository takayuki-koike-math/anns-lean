module

public import Oka.LocalDimensionStalkDimensions

/-! Analyticity and dimension inequalities for the stalk modules and their reductions modulo the base maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}
variable {P Q : IdealFamily.Ideals R} {c : ℂ →+* Coeff R ⊤}

variable (c : ℂ →+* Coeff R ⊤) (u : Layers.Lift T H g)
  (a : Atlas A) (b : Atlas B) (m : Coherent R M)

include a m in
theorem stalkDim_analytic (T : Thickening R A) (d : ℕ) :
    AnalyticSubset A {x | d ≤ stalkDim T c M x} := by
  have e : {x | d ≤ stalkDim T c M x} = locus A (moduleSupport M) d := by
    ext x
    refine ⟨fun l => ⟨?_,?_⟩,fun w => w.2.trans (stalkDim_eq T c a m x).symm.le⟩
    · exact (stalkDim_ne_bot T c a m).mp ((WithBot.bot_lt_coe _).trans_le l).ne'
    exact le_trans l (stalkDim_eq T c a m x).le
  rw [e]
  exact locus_analytic a (support_analytic_thickening T a m) (WithBot.bot_lt_coe _)

include a b m

theorem stratum_eq (q : ℕ) :
    stratum A f (moduleSupport M) q = {x | q ≤ fibreDim u c M x} := by
  ext x
  refine ⟨fun w => w.2.trans (fibreDim_eq c u a b m x).symm.le,fun l => ⟨?_,?_⟩⟩
  · exact (stalkDim_ne_bot T c a m).mp
      ((WithBot.bot_lt_coe _).trans_le (le_trans l (fibreDim_le c u a b m x))).ne'
  exact le_trans l (fibreDim_eq c u a b m x).le

theorem fibreDim_analytic (q : ℕ) :
    AnalyticSubset A {x | q ≤ fibreDim u c M x} := by
  rw [← stratum_eq c u a b m]
  exact stratum_analytic a b g (support_analytic_thickening T a m) q

theorem fibre_bound_iff (y : Y) (d : ℕ) :
    Bounded A (moduleSupport M ∩ Fiber f y) d ↔ ∀ x, f x = y → fibreDim u c M x ≤ d := by
  constructor
  · rintro h x rfl
    by_cases hx : x ∈ moduleSupport M
    · exact (fibreDim_eq c u a b m x).le.trans (h x ⟨hx,rfl⟩)
    exact (fibreDim_le c u a b m x).trans ((stalkDim_off T c hx).le.trans bot_le)
  rintro h x ⟨_,rfl⟩
  exact (fibreDim_eq c u a b m x).symm.le.trans (h x rfl)

theorem module_lower (x : X) :
    let _ := StalkRing.ring H (f x)
    stalkDim T c M x ≤ ringKrullDim (stalk S (f x)) + fibreDim u c M x := by
  by_cases hx : x ∈ moduleSupport M
  · rw [stalkDim_eq T c a m,fibreDim_eq c u a b m]
    have t := lower a b g (support_analytic_thickening T a m) (analytic_univ _) (mapsTo_univ f _) hx
    rw [ambient H b] at t
    exact t
  rw [stalkDim_off T c hx]
  exact bot_le
end Oka.Grauert.LocalDimension
