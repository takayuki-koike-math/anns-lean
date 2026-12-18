module

public import Oka.PrincipalPartsBoundedTest
public import Oka.AnalyticSetsUnions

/-! Simultaneous upper semicontinuity, analytic failure of an arbitrary upper bound, and locally closed equality strata. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

theorem AnalyticLevels.some_high (a : AnalyticLevels (X := X) H) (b : ℕ → ℕ) (n : ℕ) :
    AnalyticSubset X.A {x | ¬ ∀ i ≤ n, H x i ≤ b i} := by
  let G (i : ℕ) := {x | b i + 1 ≤ H x i}
  have e : {x | ¬ ∀ i ≤ n, H x i ≤ b i} = ⋃₀ (G '' Set.Iic n) := by
    ext x
    simp only [G,Set.sUnion_image,mem_ofPred_eq,not_forall,exists_prop,
      mem_iUnion,Set.mem_Iic,not_le,Nat.succ_le_iff]
  rw [e]
  apply AnalyticSets.finite_union ((Set.finite_Iic n).image G)
  rintro _ ⟨i,_,rfl⟩
  exact a i _

theorem Profile.excess (a : Profile (X := X) H) (b : ℕ → ℕ) :
    AnalyticSubset X.A {x | ¬ H x ≤ b} := by
  apply analytic_iff_equations.mpr
  intro x
  obtain ⟨n,V,i,t⟩ := a.test b (isCompact_singleton (x := x))
  apply (analytic_iff_equations.mp (a.levels.some_high b n) x).congr
  filter_upwards [V.isOpen.mem_nhds (i (mem_singleton x))] with z h
  exact not_congr (t z h).symm

theorem Profile.upper (a : Profile (X := X) H) (x : X) :
    ∀ᶠ z in 𝓝 x, H z ≤ H x := by
  have e : IsOpen {z | H z ≤ H x} := by
    simpa only [Set.compl_ofPred,not_not] using (a.excess (H x)).closed.isOpen_compl
  exact e.mem_nhds (show x ∈ _ from le_refl (H x))

theorem Profile.equal (a : Profile (X := X) H) (b : ℕ → ℕ) :
    ∃ E F, AnalyticSubset X.A E ∧ AnalyticSubset X.A F ∧ {x | H x = b} = E \ F := by
  refine ⟨_,_,a.levels.above b,a.excess b,?_⟩
  ext x
  simp only [mem_ofPred_eq,Set.mem_sdiff,not_not]
  exact ⟨fun e => ⟨e.ge,e.le⟩,fun e => le_antisymm e.2 e.1⟩
end Oka.Grauert.AnalyticSpace.PrincipalParts
