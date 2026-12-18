module

public import Oka.PrincipalPartsComparison
public import Oka.HilbertSamuelComparison

/-! Rationality at each point and a common range of polynomiality on a neighbourhood of any compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

theorem Profile.series (a : Profile (X := X) H) (x : X) :
    HasSeries (embeddingDimension x) (H x) :=
  (a.diagram x _ _ le_rfl le_rfl).series

theorem Profile.law (a : Profile (X := X) H) (x : X) : Law (H x) (poly (H x)) :=
  (a.series x).poly_law

theorem Profile.degree_le (a : Profile (X := X) H) (x : X) :
    (poly (H x)).natDegree ≤ embeddingDimension x :=
  (a.series x).bound

theorem Profile.polynomial (a : Profile (X := X) H) (c : IsCompact K) :
    ∃ (k : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, ∀ n ≥ k, (poly (H x)).eval (n : ℚ) = (H x n : ℚ) := by
  obtain ⟨L,l,i⟩ := exists_compact_superset c
  have t : ∀ᶠ n : ℕ in atTop, ∀ b ∈ H '' L,
      (poly b).eval (n : ℚ) = (b n : ℚ) := by
    apply (a.finite l).eventually_all.mpr
    rintro _ ⟨x,_,rfl⟩
    exact a.law x
  obtain ⟨k,u⟩ := eventually_atTop.1 t
  exact ⟨k,⟨_,isOpen_interior⟩,i,fun x h n g => u n g _ ⟨x,interior_subset h,rfl⟩⟩

theorem Profile.finite_poly (a : Profile (X := X) H) (c : IsCompact K) :
    (poly '' (H '' K)).Finite :=
  (a.finite c).image _
end Oka.Grauert.AnalyticSpace.PrincipalParts
