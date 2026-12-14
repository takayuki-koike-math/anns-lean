module

import ANNS

noncomputable section
open CategoryTheory

open scoped LinearAlgebra.Projectivization

example (n : ℕ) : ContractibleSpace (ANNS.Spheres.upperCap n) :=
  (ANNS.Spheres.euclidean_caps_contractible n).1

example : ANNS.TriangleBoundary.chainComplex.homology 1 ≅ ModuleCat.of ℤ ℤ :=
  ANNS.TriangleBoundary.chainHomologyOneIso

-- The CW complex is on mathlib's actual quotient-topology projective space.
example (n : ℕ) : Topology.CWComplex (Set.univ : Set (ℙ ℂ (Fin (n+1) → ℂ))) :=
  ANNS.Projective.cwStructure (n+1)

example (n k : ℕ) (hk : k ≤ n) :
    letI := ANNS.Projective.cwStructure (n+1)
    Nat.card (Topology.CWComplex.cell (Set.univ : Set (ℙ ℂ (Fin (n+1) → ℂ))) (2*k)) = 1 :=
  ANNS.Projective.mini_exercise_7_16_cell_count n k hk

-- The degree-one difference map of the actual singular chain groups need not be onto.
example : ¬ Function.Surjective
    ANNS.AlgebraicTopology.MayerVietorisCounterexample.chainDifference :=
  ANNS.AlgebraicTopology.MayerVietorisCounterexample.chainDifference_not_surjective

-- Compact convex bodies have actual cell charts, including dimension zero.
example {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsCompact D) (hc : Convex ℝ D) (hi : (interior D).Nonempty) :
    D ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ANNS.Cells.closedCellChart hD hc hi

/-! Downstream examples using ANNS's path order and the actual complex unit circle. -/

open ANNS.AlgebraicTopology Function CategoryTheory

example (n : ℤ) : winding (loopClass (integerLoop n)) = n := winding_integerLoop n

example (a : Pi1 Circle 1) : winding (powerInduced 3 a) = 3 * winding a :=
  winding_powerInduced 3 a

example (z : Circle) : Nat.card {w : Circle // w ^ 3 = z} = 3 := circlePower_degree 3 z

example : IsCoveringMap (circlePower 3) := circlePower_covering 3

example : ¬ IsCoveringMap restrictedCircleCover := restrictedCircleCover_not_covering

example (X : Type*) [TopologicalSpace X] [Nonempty X] :
    IsCoveringMap (twoSheetProjection X) ∧ ¬ ConnectedSpace (X ⊕ X) :=
  ⟨twoSheetProjection_covering X, twoSheet_not_connected X⟩

example (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] (x y : X) :
    Nonempty (Pi1 X x ≃* Pi1 X y) := ⟨mini_7_1_iii x y⟩

example : Nonempty (Pi1 (Torus 2) (fun _ ↦ 1) ≃* Multiplicative (Fin 2 → ℤ)) :=
  ⟨torusWindingIso 2⟩

example (x : Fin 3 → ℝ) :
    ∃! y : Fin 3 → ℝ, y ∈ unitFundamentalDomain 3 ∧ torusCover 3 y = torusCover 3 x :=
  fundamentalDomain_unique 3 x

example (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    CategoryTheory.Limits.IsZero (IntegralSingularHomology X 1) :=
  integralSingularHomology_isZero_of_contractible X 1 (by decide)

example (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] :
    Nonempty (IntegralSingularHomology X 0 ≅ ModuleCat.of ℤ (ULift ℤ)) :=
  ⟨integralSingularHomologyZeroIso X⟩
