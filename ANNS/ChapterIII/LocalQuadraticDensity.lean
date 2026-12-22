module

public import ANNS.ChapterIII.TopDegreeDensity
public import ANNS.ChapterIII.HermitianChartMeasure

/-! # ANNS III.2.(182). Locally L² coefficients yield a locally integrable top density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

open MeasureTheory TopologicalSpace

def LocalSquare (D : Opens (H n)) (u : H n → H r) : Prop :=
  ∀ K : Set (H n), K ⊆ D → IsCompact K → ∀ i,
    MemLp (fun z ↦ u z i) 2 (MeasureTheory.volume.restrict K)

theorem mixed_density {D : Opens (H n)} {u v : H n → H r}
    (hu : LocalSquare D u) (hv : LocalSquare D v)
    {M : H n → Mat r} (hm : ∀ i j, ContinuousOn (fun z ↦ M z i j) D) :
    LocallyIntegrableOn (fun z ↦ star (v z) ⬝ᵥ M z *ᵥ u z) D := by
  rw [locallyIntegrableOn_iff D.isOpen.isLocallyClosed]
  intro K hk hc
  have he (z : H n) : star (v z) ⬝ᵥ M z *ᵥ u z =
      ∑ i,∑ j,(star (v z i) * u z j) * M z i j := by
    simp only [dotProduct,mulVec,Pi.star_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [he,IntegrableOn]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have h : IntegrableOn (fun z ↦ star (v z i) * u z j) K :=
    (hv K hk hc i).star.integrable_mul (hu K hk hc j)
  exact h.mul_continuousOn ((hm i j).mono hk) hc

def coordinateDensity (A : H n → Mat n) (M : H n → Mat r) (u v : H n → H r) (z : H n) : ℂ :=
  (A z).det * fiber (A z) (M z) (topVector (u z) n) (topVector (v z) n)

theorem local_density {D : Opens (H n)} {u v : H n → H r}
    (hu : LocalSquare D u) (hv : LocalSquare D v)
    {M : H n → Mat r} (hm : ∀ i j, ContinuousOn (fun z ↦ M z i j) D)
    {A : H n → Mat n} (ha : ∀ z ∈ D, (A z).PosDef) :
    LocallyIntegrableOn (coordinateDensity A M u v) D := by
  refine (mixed_density hu hv hm).congr ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
  exact (canonical_matrix (ha z hz) (M z) (u z) (v z)).symm

end ANNS.ChapterIII.Bidegree.FiberHodge
