module

public import Oka.PrincipalPartsAbsolute
public import Oka.AnalyticSetsIntersection

/-! Comparison of an entire length profile with a prescribed lower bound, finite on neighbourhoods of compact sets. -/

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

def AnalyticLevels (H : X → ℕ → ℕ) : Prop :=
  ∀ n k, AnalyticSubset X.A {x | k ≤ H x n}

variable {H : X → ℕ → ℕ} {K : Set X}

theorem AnalyticLevels.above (h : AnalyticLevels (X := X) H) (b : ℕ → ℕ) :
    AnalyticSubset X.A {x | b ≤ H x} := by
  have e : {x | b ≤ H x} = ⋂ n, {x | b n ≤ H x n} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact Iff.rfl
  rw [e]
  exact AnalyticSets.arbitrary X.atlas _ (fun n => h n (b n))

theorem AnalyticLevels.compact (h : AnalyticLevels (X := X) H) (b : ℕ → ℕ) (c : IsCompact K) :
    ∃ (r : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, b ≤ H x ↔ ∀ n ≤ r, b n ≤ H x n := by
  obtain ⟨F,V,i,e⟩ := AnalyticSets.compact X.atlas
    (fun n => {x | b n ≤ H x n}) (fun n => h n (b n)) c
  refine ⟨F.sup id,V,i,fun x t => ⟨fun a n _ => a n,fun a n => ?_⟩⟩
  exact mem_iInter.mp ((e x t).mpr (mem_iInter.mpr fun j =>
    a j.val (Finset.le_sup (f := id) j.property))) n

abbrev absoluteLength (M : SheafOfModules.{0} X.R) (x : X) (n : ℕ) :=
  LocalRank.lengthAt X.T X.scalars M x (n+1)

theorem analytic_absolute (m : Coherent X.R M) :
    AnalyticLevels (X := X) (absoluteLength M) :=
  jet_jump m

theorem analytic_relative (f : X ⟶ Y) (m : Coherent X.R M) :
    AnalyticLevels (X := X) (relativeLength f M) :=
  relative_jump f m
end Oka.Grauert.AnalyticSpace.PrincipalParts
