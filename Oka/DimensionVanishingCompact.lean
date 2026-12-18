module

public import Oka.DimensionVanishingPatchDimension
public import Oka.FibreDimensionSupport

/-! Cohomology of coherent modules vanishes strictly above the Krull dimension of a compact analytic support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {k : ℕ} {C K L E F G : Set X}
variable {U V W : Opens X} {t : X → Fin k → ℂ} {D B : Fin k → Set ℂ}
variable {A : Functions X} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} R}
variable (J : InjectiveResolution M) (T : Thickening R A) (m : Coherent R M)

open AnalyticDimension

include T in
theorem compact_bound (a : Atlas A) (h : AnalyticSubset A E) (c : IsCompact E)
    (b : Bounded A E k) : Reduction.AmbientBound R k E := by
  intro q hq L l j
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero =>
      have z : k = 0 := by omega
      subst k
      exact Adic.finite_support L ((c.finite (zero_discrete a h b)).subset l) 0
    | succ n =>
      let I := injectiveResolution L
      apply vanish I l
      apply patch I c
      intro p hp
      obtain ⟨V,r,t⟩ := local_patch I T j a h l hp (b p hp)
      exact ⟨V,r,fun K v i => ⟨t K v i n (by omega),t K v i (n+1) (by omega)⟩⟩

include T m in
theorem cohomology (a : Atlas A) (c : IsCompact (moduleSupport M))
    (b : Bounded A (moduleSupport M) k) {q : ℕ} (hq : k < q) :
    Subsingleton ((under M).H q) :=
  compact_bound T a (support_analytic_thickening T a m) c b q hq M Subset.rfl m

theorem cd_le (a : Atlas A) (h : AnalyticSubset A E) (c : IsCompact E)
    (b : Bounded A E k) : CohomologicalDimension.cd a c ≤ k :=
  (CohomologicalDimension.le_iff a c k).mpr (compact_bound A.trivialThickening a h c b)
end Oka.Grauert.DimensionVanishing
