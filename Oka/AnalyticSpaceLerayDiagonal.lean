module

public import Oka.AnalyticSpaceLerayCokernel

/-! Finite diagonal sums of a double family of objects, with transport of each summand. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Horseshoe


namespace LeraySplitting


variable {C : Type*} [Category* C] [Abelian C]

def diagonal (F : ℕ → ℕ → C) : ℕ → C
  | 0 => F 0 0
  | n+1 => F (n+1) 0 ⊞ diagonal (fun p q => F p (q+1)) n

def diagonalIso {F G : ℕ → ℕ → C} (e : ∀ p q, F p q ≅ G p q) :
    ∀ n, diagonal F n ≅ diagonal G n
  | 0 => e 0 0
  | n+1 => biprod.mapIso (e (n+1) 0)
      (diagonalIso (F := fun p q => F p (q+1)) (G := fun p q => G p (q+1))
        (fun p q => e p (q+1)) n)

def expand {F G : ℕ → ℕ → C} {A : C} (n : ℕ)
    (h : F (n+1) 0 ≅ A ⊞ G (n+1) 0) (e : ∀ p q, F p (q+1) ≅ G p (q+1)) :
    diagonal F (n+1) ≅ A ⊞ diagonal G (n+1) :=
  biprod.mapIso h (diagonalIso (F := fun p q => F p (q+1))
    (G := fun p q => G p (q+1)) e n) ≪≫ biprod.associator _ _ _
end LeraySplitting
end Oka.Grauert.AnalyticSpace
