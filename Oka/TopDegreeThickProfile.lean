module

public import Oka.TopDegreeThickShort
public import Oka.PrincipalPartsComparison

/-! All-order Hilbert--Samuel results for the cohomology of actual infinitesimal fibres, including simultaneous upper semicontinuity and generic constancy. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open PrincipalParts
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (t : Bound f M q)
include h m t

theorem thick_profile : Profile (X := Y) (thickDimension f M q) := by
  have e : thickDimension f M q = absoluteLength ((image f q).obj M) :=
    funext fun y => funext fun n => thick_length h m (t y) n
  rw [e]
  exact absolute_profile (on_support f h m q)

theorem thick_upper (y : Y) :
    ∀ᶠ z in 𝓝 y, ∀ n, thickDimension f M q z n ≤ thickDimension f M q y n :=
  (thick_profile h m t).upper y

theorem thick_condition (P : (ℕ → ℕ) → Prop) (p : Monotone P) :
    AnalyticSubset Y.A {y | P (thickDimension f M q y)} :=
  (thick_profile h m t).increasing P p

theorem thick_finite_range {K : Set Y} (c : IsCompact K) :
    (thickDimension f M q '' K).Finite :=
  (thick_profile h m t).finite c

theorem thick_generic {E : Set Y} (a : AnalyticSubset Y.A E)
    (r : AnalyticSets.Irreducible Y.A E) :
    ∃ (b : ℕ → ℕ) (F : Set Y), AnalyticSubset Y.A F ∧ F ⊆ E ∧ closure (E \ F) = E ∧
      (∀ y ∈ E, b ≤ thickDimension f M q y) ∧
      ∀ y ∈ E, thickDimension f M q y = b ↔ y ∉ F :=
  (thick_profile h m t).generic a r
end Oka.Grauert.AnalyticSpace.TopDegree
