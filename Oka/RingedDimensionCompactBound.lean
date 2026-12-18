module

public import Oka.RingedDimensionTheorem

/-! Uniform bounds for local dimensions along compact sets and the induced bound on any supported coherent module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

theorem spaceDim_finite (x : X) : ∃ n : ℕ, a.spaceDim x = n := by
  rw [a.spaceDim_eq]
  exact localDim_finite a.analytic.atlas (mem_univ x)

theorem open_le (n : ℕ) : IsOpen {x | a.spaceDim x ≤ n} := by
  have e : {x | a.spaceDim x ≤ n} = {x | (n+1 : ℕ) ≤ a.spaceDim x}ᶜ := by
    ext x
    obtain ⟨k,v⟩ := a.spaceDim_finite x
    rw [mem_ofPred_eq,mem_compl_iff,mem_ofPred_eq,v,Nat.cast_le,Nat.cast_le]
    omega
  rw [e]
  exact (a.analytic.equations_iff_coherent.mp (a.space_locus _)).1.isOpen_compl

theorem dimension_compact (e : IsCompact E) :
    ∃ n : ℕ, ∀ x ∈ E, a.spaceDim x ≤ n := by
  let V (n : ℕ) := {x | a.spaceDim x ≤ n}
  have i : E ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n,t⟩ := a.spaceDim_finite x
    exact mem_iUnion.mpr ⟨n,t.le⟩
  obtain ⟨s,k⟩ := e.elim_finite_subcover V a.open_le i
  refine ⟨s.sup id,fun x hx => ?_⟩
  obtain ⟨n,j,l⟩ := mem_iUnion₂.mp (k hx)
  exact le_trans l (Nat.cast_le.mpr (Finset.le_sup (f := id) j))

theorem compact_support_dim (e : IsCompact E) :
    ∃ n : ℕ, ∀ {L : SheafOfModules.{0} R}, moduleSupport L ⊆ E →
      Coherent R L → ∀ x, a.moduleDim L x ≤ n := by
  obtain ⟨n,t⟩ := a.dimension_compact e
  refine ⟨n,fun {L} h m x => ?_⟩
  by_cases w : x ∈ moduleSupport L
  · exact (a.module_le m x).trans (t _ (h w))
  exact (LocalDimension.stalkDim_off a.analytic.thick d w).le.trans bot_le
end Oka.Grauert.Ringed.IsComplexSpace
