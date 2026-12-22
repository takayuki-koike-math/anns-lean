module

public import Oka.HyperLerayEuler
public import Oka.AnalyticSpaceCohomologyNumbers

/-! Leray bounds and the direct image formula for the previously defined cohomology numbers on bundled analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 148000
variable {X Y : AnalyticSpace} (f : X ⟶ Y) {M : SheafOfModules.{0} X.R}

theorem number_eq (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) :
    number X M = cohomDim X.scalars M := funext fun i => (cohomDim_eq X.scalars M i).symm

theorem chi_eq (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) :
    chi X M = sheafChi X.scalars M := congrArg Curve.alternating (number_eq X M)

theorem leray_morse (h : IsCompact (moduleSupport M)) (t : Coherent X.R M) :
    Numeric.NaturalMorse (Numeric.natSum (fun j => number Y ((AnalyticSpace.image f j).obj M)))
      (number X M) := by
  simp only [number_eq]
  exact Hyper.leray_morse (IsComplexSpace.of_space X) (IsComplexSpace.of_space Y)
    (σ := f.lift.σ) f.constants h (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t

theorem leray_weak (h : IsCompact (moduleSupport M)) (t : Coherent X.R M) (n : ℕ) :
    number X M n ≤ ∑ j ∈ Finset.range (n+1), number Y ((AnalyticSpace.image f j).obj M) (n-j) :=
  (leray_morse f h t).weak n

theorem leray_chi (h : IsCompact (moduleSupport M)) (t : Coherent X.R M) :
    chi X M = ∑ᶠ j : ℕ, (-1 : ℤ)^j * chi Y ((AnalyticSpace.image f j).obj M) := by
  simp only [chi_eq]
  exact Hyper.leray_chi (IsComplexSpace.of_space X) (IsComplexSpace.of_space Y)
    (σ := f.lift.σ) f.constants h t
end Oka.Grauert.AnalyticSpace.Cohomology
