module

public import Oka.CompactCohomologicalDimension
public import Oka.SupportObstructionRank
public import Oka.AdicFiniteSupport

/-! The bound is sharp for nonempty compact sets, and dimension zero characterizes finite compact analytic subsets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologicalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer AnalyticSheaf Stein Remmert Serre Reduction
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {A : Functions X} {Z K : Set X} (a : Atlas A) (hZ : IsCompact Z)


theorem attained (hne : Z.Nonempty) :
    ∃ L : SheafOfModules.{0} A.R, moduleSupport L ⊆ Z ∧ Coherent A.R L ∧
      ¬ Subsingleton ((under L).H (cd a hZ)) := by
  by_cases h : cd a hZ = 0
  · rw [h]
    obtain ⟨x,hx⟩ := hne
    let L := QuotientSheaf A {x}
    have hL : moduleSupport L ⊆ Z := by
      rw [show moduleSupport L = _ from quotient_support A {x},isClosed_singleton.closure_eq]
      exact singleton_subset_iff.mpr hx
    refine ⟨L,hL,quotient_coherent a (a.analytic_finite (finite_singleton x)),?_⟩
    intro hs
    let v := action (quotientMap A {x}) ⊤ (1 : Coeff A.R ⊤)
    have he : v = 0 := (hzero L).injective (hs.elim _ _)
    have e := value_map (A := A) (E := {x}) (U := ⊤) ⟨x,trivial⟩ rfl 1
    change value (A := A) (E := {x}) (U := ⊤) ⟨x,trivial⟩ rfl v = _ at e
    rw [he,value_zero,map_one] at e
    exact zero_ne_one e
  exact positive_attained a hZ (Nat.pos_of_ne_zero h)

theorem finite_zero (hf : Z.Finite) : cd a hZ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (le_iff a hZ 0).mpr
  intro i hi L hL _
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ n => exact Adic.finite_support L (hf.subset hL) n

theorem zero_iff (ha : AnalyticSubset A Z) : cd a hZ = 0 ↔ Z.Finite := by
  refine ⟨fun hz => ?_,finite_zero a hZ⟩
  by_contra hi
  obtain ⟨F,hF,h,_,e⟩ := SupportedFibres.every_excess a hZ ha hi 1
  let L := SupportedFibres.K A h
  have := bound a hZ 1 (by omega) L (SupportedFibres.kernel_support h hZ)
    (SupportedFibres.kernel_finite a ha h hF)
  let _ := Serre.complexModule a.scalars L 1
  have h₀ : SupportedFibres.rankOne a L = 0 := Module.finrank_zero_of_subsingleton
  change SupportedFibres.rankOne a L = _ at e
  omega

end Oka.Grauert.CohomologicalDimension
