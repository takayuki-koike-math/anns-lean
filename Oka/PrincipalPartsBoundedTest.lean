module

public import Oka.PrincipalPartsShape

/-! Uniform tests for domination by a fixed numerical function, depending on the embedding dimension and the bound only. -/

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

structure Profile (H : X → ℕ → ℕ) : Prop where
  levels : AnalyticLevels (X := X) H
  diagram : ∀ x : X, ∀ d r, embeddingDimension x ≤ d → H x 0 ≤ r →
    HilbertSamuel.Realized d r (H x)

theorem absolute_profile (m : Coherent X.R M) :
    Profile (X := X) (absoluteLength M) :=
  ⟨analytic_absolute m,fun _ _ _ => absolute_shape m⟩

theorem relative_profile (f : X ⟶ Y) (m : Coherent X.R M) :
    Profile (X := X) (relativeLength f M) :=
  ⟨analytic_relative f m,fun _ _ _ => relative_shape f m⟩

theorem dimension_compact (c : IsCompact K) :
    ∃ d, ∀ x ∈ K, embeddingDimension x ≤ d := by
  let U (d : ℕ) := {x : X | embeddingDimension x ≤ d}
  have i : K ⊆ ⋃ d, U d := fun x _ => mem_iUnion.mpr ⟨embeddingDimension x,le_refl (embeddingDimension x)⟩
  obtain ⟨F,t⟩ := c.elim_finite_subcover U (dimension_upper X) i
  refine ⟨F.sup id,fun x hx => ?_⟩
  obtain ⟨d,k,h⟩ := mem_iUnion₂.mp (t hx)
  exact le_trans h (Finset.le_sup (f := id) k)

theorem universal_test (d : ℕ) (b : ℕ → ℕ) :
    ∃ n, ∀ (Z : AnalyticSpace) (T : Z → ℕ → ℕ), Profile (X := Z) T →
      ∀ z : Z, embeddingDimension z ≤ d → (T z ≤ b ↔ ∀ i ≤ n, T z i ≤ b i) := by
  obtain ⟨n,t⟩ := HilbertSamuel.finite_test d (b 0) b
  exact ⟨n,fun _ _ a z e => ⟨fun u k _ => u k,
    fun l => (t _ (a.diagram z _ _ e (l 0 (Nat.zero_le _)))).mp l⟩⟩

theorem Profile.test (a : Profile (X := X) H) (b : ℕ → ℕ) (c : IsCompact K) :
    ∃ (n : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ z ∈ V, H z ≤ b ↔ ∀ i ≤ n, H z i ≤ b i := by
  obtain ⟨d,h⟩ := dimension_compact c
  obtain ⟨n,t⟩ := universal_test d b
  exact ⟨n,⟨_,dimension_upper X d⟩,fun _ k => h _ k,t X H a⟩
end Oka.Grauert.AnalyticSpace.PrincipalParts
