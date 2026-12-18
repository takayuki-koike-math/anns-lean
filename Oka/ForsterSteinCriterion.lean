module

public import Oka.ForsterEmbeddingCriterion
public import Oka.ConvexUniqueness

/-! Steinness is equivalent to convexity and point separation tested using the full, possibly nonreduced, global section ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

def value (s : Coeff X.R ⊤) (x : X) : ℂ := X.A.val (X.T.map ⊤ s) x

theorem value_eq (s : Coeff X.R ⊤) (x : X) :
    X.residue x (global X.R x s) = value s x :=
  eval_germ X.T (show x ∈ (⊤ : Opens X) from trivial) s

def hull (X : AnalyticSpace) (K : Set X) : Set X :=
  {x | ∀ (s : Coeff X.R ⊤) (r : ℝ), (∀ y ∈ K, ‖value s y‖ ≤ r) → ‖value s x‖ ≤ r}

def HolomorphicallyConvex (X : AnalyticSpace) : Prop :=
  ∀ K : Set X, IsCompact K → IsCompact (hull X K)

def SeparatesPoints (X : AnalyticSpace) : Prop :=
  ∀ x y : X, x ≠ y → ∃ s : Coeff X.R ⊤, value s x ≠ value s y

theorem hull_eq (H : IsStein X.A) (K : Set X) : hull X K = X.A.hull K := by
  apply Set.Subset.antisymm
  · intro p t s r k
    obtain ⟨u,rfl⟩ := X.T.map_surjective H X.coherent s
    exact t u r k
  · exact fun _ t s r k => t (X.T.map ⊤ s) r k

theorem stein_iff (X : AnalyticSpace) :
    IsStein X.A ↔ HolomorphicallyConvex X ∧ SeparatesPoints X := by
  constructor
  · intro H
    refine ⟨fun K h => (hull_eq H K).symm ▸ H.convex K h,?_⟩
    intro x y t
    obtain ⟨s,l⟩ := H.separate x y t
    obtain ⟨u,rfl⟩ := X.T.map_surjective H X.coherent s
    exact ⟨u,l⟩
  rintro ⟨h,t⟩
  apply (Convexity.stein_iff X.atlas).mpr
  constructor
  · intro K k
    exact (h K k).of_isClosed_subset (X.A.hull_closed K)
      (fun _ a s r l => a (X.T.map ⊤ s) r l)
  · intro x y e
    obtain ⟨s,l⟩ := t x y e
    exact ⟨X.T.map ⊤ s,l⟩
end Oka.Grauert.Forster
