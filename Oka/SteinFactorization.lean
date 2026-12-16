module

public import Oka.SteinFactorAtlas

/-! Stein factorization of proper holomorphic maps of reduced analytic spaces. The middle structure sheaf is the actual direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


theorem map_unique (g h : Map A B f) : g = h := by
  have e : g.ringMap = h.ringMap := by
    ext U t
    change pull g.ringMap U.unop t = pull h.ringMap U.unop t
    exact A.ext fun x => (g.ev t x).trans (h.ev t x).symm
  cases g
  cases h
  congr

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)

abbrev functions := (descent a b g hf).model
abbrev connectedMap : Map A (functions a b g hf) (π f) := (descent a b g hf).projection
abbrev finiteMap : Map (functions a b g hf) B (δ f) :=
  (descent a b g hf).descended (δ f) g

include a b g hf

theorem atlas : Atlas (functions a b g hf) := by
  have := hausdorff a b g hf
  have := locally_compact a b g hf
  have := second_countable a b g hf
  exact atlas_of_full a b (connectedMap a b g hf) (finiteMap a b g hf) (descent a b g hf).full
    (proper_point a b g hf) (proper_out hf) (finite_out a b g hf)

theorem local_embeddings : LocalEmbeddings (functions a b g hf) := by
  have := locally_compact a b g hf
  exact atlas_iff_embeddings.mp (atlas a b g hf)

theorem structure_iso : IsIso (connectedMap a b g hf).ringMap :=
  (descent a b g hf).projection_iso

theorem composite : (connectedMap a b g hf).comp (finiteMap a b g hf) = g :=
  map_unique _ _

/-- A simultaneous statement of the topology, holomorphicity, connectedness and sheaf isomorphism. -/
theorem factorization :
    T2Space (Middle f) ∧ LocallyCompactSpace (Middle f) ∧ SecondCountableTopology (Middle f) ∧
    ∃ (C : Functions (Middle f)) (u : Map A C (π f)) (v : Map C B (δ f)),
      Atlas C ∧ u.comp v = g ∧ IsProperMap (π f) ∧ Function.Surjective (π f) ∧
      (∀ z, IsConnected (Fiber (π f) z)) ∧ IsIso u.ringMap ∧
      IsProperMap (δ f) ∧ FiniteOver (δ f) :=
  ⟨hausdorff a b g hf,locally_compact a b g hf,second_countable a b g hf,
    functions a b g hf,connectedMap a b g hf,finiteMap a b g hf,atlas a b g hf,
    composite a b g hf,proper_point a b g hf,(quotient f).surjective,
    connected,structure_iso a b g hf,proper_out hf,finite_out a b g hf⟩
end Oka.Grauert.SteinFactor
