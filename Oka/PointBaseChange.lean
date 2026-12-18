module

public import Oka.PointFormalFunctions
public import Oka.LocalLevelDimension
public import Oka.LocalFibreRank
public import Oka.RelativeCohomologicalDimension

/-! Top-degree base change and uniform finite tests at any point of an analytic base, without a choice of global equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension


abbrev pointLevel (n : ℕ) := cohomology u M q c p (coordinates D b p) n

abbrev pointTransition := transition u M q c p (coordinates D b p)

abbrev pointChange (n : ℕ) :=
  change u M q c p (coordinates D b p) a (coordinates_closed D b p) n

include a b hf

theorem dimension_iff_point (n : ℕ) :
    relative M p a hf ≤ q ↔ LevelBound u q c p (coordinates D b p) (n+1) (moduleSupport M) :=
  (relative_le u M q p a b hf).trans
    (dimension_iff u M q c p _ a b hf (coordinates_closed D b p) le_rfl n)

include hM

theorem top_base_change (h : relative M p a hf ≤ q) (n : ℕ) :
    Function.Bijective (pointChange u M q c p a b n) :=
  top_change u M q c p _ a b hf (coordinates_closed D b p) le_rfl
    ((relative_le u M q p a b hf).mp h) hM n

theorem finite_base_change (h : (moduleSupport M ∩ Fiber f p).Finite) (n : ℕ) :
    Function.Bijective (pointChange u M q c p a b n) :=
  finite_change u M q c p _ a b hf (coordinates_closed D b p) le_rfl hM h n

include c in
theorem uniform_detection :
    ∃ n ≥ 1, ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      pointTransition u M q c p b k n = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) :=
  detection u M c p _ a (coordinates_closed D b p) b hf hM le_rfl

theorem extension_test (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ (q : ℕ) (x : pointLevel u M q c p b n),
      (∃ v, pointTransition u M q c p b k n v = x) ↔
        ∃ w : E u q c p M, toLevel u M q c p a b n w = x := by
  obtain ⟨r,h⟩ := estimates u M c p _ a (coordinates_closed D b p) b hf hM n
  exact ⟨r,fun k hk q x => Submodule.ext_iff.mp (h k hk q).2 x⟩

theorem jet_finite (hc : (D.map ⊤).comp c = b.scalars) (n : ℕ) :
    FiniteDimensional ℂ (jet u M q c p (maximal D p) n) :=
  finite_jet u M q c p _ a b hf hM (coordinates_closed D b p) hc n

omit [SecondCountableTopology Y] in
theorem level_finite (hc : (D.map ⊤).comp c = b.scalars) (n : ℕ) :
    FiniteDimensional ℂ (pointLevel u M q c p b n) :=
  finite_level u M q c p _ a b hf hM (coordinates_closed D b p) hc n

end Oka.Grauert.LocalAdic
