module

public import Oka.NormalizeFactorMap
public import Oka.SteinFactorization

/-! The universal mapping property of the normalization in terms of actual holomorphic maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- A map of a normal space into a reduced space admits a unique holomorphic
lift to its normalization if the normal locus has dense inverse image. -/
theorem universal (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : Normal B) :
    ∃! k : TopCat.of Y ⟶ TopCat.of (Branch A),
      k ≫ projection A = j ∧ Nonempty (Grauert.Map B (functions A) k) :=
  ⟨factor a c u d n,⟨factor_projection a c u d n,⟨factorMap a c u d n⟩⟩,
    fun _ h => factor_unique a c u d n h.1⟩

theorem universal_map (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : Normal B) :
    ∃! k : Σ i : TopCat.of Y ⟶ TopCat.of (Branch A), Grauert.Map B (functions A) i,
      k.1 ≫ projection A = j := by
  refine ⟨⟨_,factorMap a c u d n⟩,factor_projection a c u d n,?_⟩
  rintro ⟨k,h⟩ e
  have hk : k = factor a c u d n := factor_unique a c u d n e
  subst k
  exact congrArg (Sigma.mk _) (SteinFactor.map_unique h _)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem dense_of_regular (e : Dense (j ⁻¹' reg A)) : Dense (normalPart A j) :=
  e.mono fun _ h => normalPart_iff.mpr (regular_normal h)

theorem universal_regular (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (j ⁻¹' reg A)) (n : Normal B) :
    ∃! k : TopCat.of Y ⟶ TopCat.of (Branch A),
      k ≫ projection A = j ∧ Nonempty (Grauert.Map B (functions A) k) :=
  universal a c u (dense_of_regular d) n
end Oka.Grauert.Normalize
