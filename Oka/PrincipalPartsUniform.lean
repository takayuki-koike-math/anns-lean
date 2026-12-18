module

public import Oka.PrincipalPartsFibreShort

/-! Uniform finite tests for isolation of the support on fibres and for the lengths of all isolated fibre stalks around a compact set. -/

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

open AnalyticDimension

theorem AnalyticLevels.bound {H : X → ℕ → ℕ}
    (h : AnalyticLevels (X := X) H)
    (t : ∀ x, ∀ n r, n ≤ r → H x n ≤ n → H x r ≤ r) {K : Set X} (c : IsCompact K) :
    ∃ (r : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, (∃ n, H x n ≤ n) ↔ H x r ≤ r := by
  obtain ⟨r,V,i,u⟩ := h.compact (fun n => n+1) c
  refine ⟨r,V,i,fun x hx => ⟨fun ⟨n,l⟩ => ?_,fun v => ⟨r,v⟩⟩⟩
  by_contra! b
  have a : (fun k => k+1) ≤ H x :=
    (u x hx).mpr (fun k j => Nat.succ_le_of_lt (lt_of_not_ge
      (fun e => (not_lt.mpr (t x k r j e)) b)))
  exact Nat.not_succ_le_self n ((a n).trans l)

theorem fibre_uniform (f : X ⟶ Y) (m : Coherent X.R M) {K : Set X} (c : IsCompact K) :
    ∃ (r : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, localDim X.A (moduleSupport M ∩ fibreSet f x) x ≤ 0 ↔
        FibreShort f M x r := by
  have a (x : X) (n r : ℕ) (i : n ≤ r) (l : relativeLength f M x n ≤ n) :
      relativeLength f M x r ≤ r := by
    have s := (fibre_short_iff f m).mpr l
    exact (fibre_short_iff f m).mp ⟨s.1,s.2.trans i⟩
  obtain ⟨r,V,i,u⟩ := (analytic_relative f m).bound a c
  refine ⟨r,V,i,fun x hx => ?_⟩
  simp only [← short_exists f m x,fibre_short_iff f m]
  exact u x hx
end Oka.Grauert.AnalyticSpace.PrincipalParts
