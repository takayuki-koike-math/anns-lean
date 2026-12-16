module

public import Oka.InfiniteFibreLocus
public import Oka.RelativeCohomologicalDimension

/-! The positive relative cohomological dimension locus is analytic, including for nilpotent thickenings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R} {D : Thickening S B}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]


theorem analytic_infinite (g : Map A B f) (a : Atlas A) (b : Atlas B) (hf : IsProperMap f) :
    AnalyticSubset B {p | (Fiber f p).Infinite} := by
  have h : IsProperMap (fun x : (univ : Set X) => f x.val) :=
    hf.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap
  simpa only [univ_inter] using FibrePairs.infinite_analytic a b g (analytic_univ A) h

theorem analytic_on_support (g : Map A B f) (T : Thickening R A)
    (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M) :
    AnalyticSubset B {p | (moduleSupport M ∩ Fiber f p).Infinite} :=
  FibrePairs.infinite_analytic a b g (support_analytic_thickening T a hM) hf

open CohomologicalDimension

theorem analytic_positive (g : Map A B f) (T : Thickening R A)
    (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M) :
    AnalyticSubset B {p | 0 < relative M p a hf} := by
  have e : {p | 0 < relative M p a hf} =
      {p | (moduleSupport M ∩ Fiber f p).Infinite} :=
    Set.ext fun p => Nat.pos_iff_ne_zero.trans (not_congr (relative_zero M p a b hf g T hM))
  rw [e]
  exact analytic_on_support g T a b hf hM

theorem analytic_obstruction {g : Map A B f} {T : Thickening R A}
    (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M)
    (hM : Coherent R M) :
    AnalyticSubset B {p | ∃ K : SheafOfModules.{0} R, moduleSupport K ⊆ moduleSupport M ∧
      Coherent R K ∧ p ∈ moduleSupport (Parameter.image u K 1)} := by
  have e : {p | ∃ K : SheafOfModules.{0} R, moduleSupport K ⊆ moduleSupport M ∧
      Coherent R K ∧ p ∈ moduleSupport (Parameter.image u K 1)} =
        {p | (moduleSupport M ∩ Fiber f p).Infinite} := by
    ext p
    change (∃ _, _) ↔ ¬ _
    rw [degree_one u M p a b hf hM]
    simp only [Adic.Upper,not_forall,not_not,exists_prop,Nat.zero_add]
  rw [e]
  exact analytic_on_support g T a b hf hM
end Oka.Grauert.SupportedFibres
