module

public import Oka.IntrinsicFibreDimension
public import Oka.SerreSupport

/-! The least nonnegative degree bounding coherent cohomology with support in a compact set of a complex analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologicalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Remmert Serre Reduction
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {A : Functions X} {Z K : Set X} (a : Atlas A) (hZ : IsCompact Z)


include a hZ in
theorem bounded : ∃ n : ℕ, AmbientBound A.R n Z := by
  have e := (quotient_support A Z).trans hZ.isClosed.closure_eq
  obtain ⟨n,h⟩ := cohomology_bound (N := QuotientSheaf A Z) (unthick A) a (by rwa [e])
  exact ⟨n,fun i hi L hL hc => h (show moduleSupport L ⊆ moduleSupport (QuotientSheaf A Z) by
    rwa [e]) hc i hi.le⟩

def cd : ℕ := Nat.find (bounded a hZ)

theorem bound : AmbientBound A.R (cd a hZ) Z := Nat.find_spec (bounded a hZ)

theorem le_iff (q : ℕ) : cd a hZ ≤ q ↔ AmbientBound A.R q Z :=
  ⟨fun e i hi => bound a hZ i (e.trans_lt hi),Nat.find_min' (bounded a hZ)⟩

theorem mono (hK : IsCompact K) (e : K ⊆ Z) : cd a hK ≤ cd a hZ :=
  (le_iff a hK _).mpr fun i hi L h => bound a hZ i hi L (h.trans e)

theorem independent (b : Atlas A) : cd a hZ = cd b hZ :=
  le_antisymm ((le_iff a hZ _).mpr (bound b hZ)) ((le_iff b hZ _).mpr (bound a hZ))

theorem positive_attained (hp : 0 < cd a hZ) :
    ∃ L : SheafOfModules.{0} A.R, moduleSupport L ⊆ Z ∧ Coherent A.R L ∧
      ¬ Subsingleton ((under L).H (cd a hZ)) := by
  by_contra! h
  suffices cd a hZ ≤ cd a hZ - 1 by omega
  apply (le_iff a hZ _).mpr
  intro i hi L hz hl
  rcases (show cd a hZ ≤ i by omega).eq_or_lt with e|e
  · rw [← e]
    exact h L hz hl
  exact bound a hZ i e L hz hl

end Oka.Grauert.CohomologicalDimension
