module

public import Oka.NormalizeTheorem

/-! Every normalization induces an isomorphism over the full regular locus. -/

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

variable {j : TopCat.of Y ⟶ TopCat.of X} {g : Grauert.Map B A j}

theorem IsNormalization.bijective (n : IsNormalization g) :
    Function.Bijective (Locality.part j (regularOpen A)) := by
  refine ⟨n.regular.emb.injective,?_⟩
  intro x
  obtain ⟨y,hy⟩ := n.onto x.val
  have r : j y ∈ regularOpen A := hy.symm ▸ x.property
  exact ⟨⟨y,r⟩,Subtype.ext hy⟩

/-- Actual isomorphism on the inverse image of the regular locus. -/
def IsNormalization.equiv (n : IsNormalization g) :
    pre j (regularOpen A) ≃ₜ regularOpen A :=
  (Equiv.ofBijective _ n.bijective).toHomeomorphOfContinuousOpen
    n.regular.emb.continuous n.regular.emb.isOpenMap

theorem IsNormalization.chart (n : IsNormalization g) :
    Chart (onOpen B (pre j (regularOpen A))) (onOpen A (regularOpen A)) n.equiv :=
  n.regular

theorem IsNormalization.injective (n : IsNormalization g) {y z : Y}
    (e : j y = j z) (h : j y ∈ reg A) : y = z := by
  have h' : j z ∈ reg A := e ▸ h
  exact congrArg Subtype.val
    (n.bijective.injective (a₁ := ⟨y,h⟩) (a₂ := ⟨z,h'⟩) (Subtype.ext e))
end Oka.Grauert.Normalize
