module

public import ANNS.ChapterIII.HypersurfaceOrder
public import ANNS.ChapterIII.LiftedParameters
public import ANNS.ChapterIII.SmoothAnalyticGerm

/-! # ANNS III.2.62. The reduced equation has a nonzero linear term at every smooth point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

open Dimension SmoothLocus IsLocalRing

theorem parameter_drop {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {J : Ideal S} (t : Fin n → S) (he : maximalIdeal S = Ideal.span (range t) ⊔ J)
    (hj : J ≤ maximalIdeal S ^ 2) : ringKrullDim S ≤ n := by
  have hm : maximalIdeal S = Ideal.span (range t) := by
    apply le_antisymm _ (le_sup_left.trans_eq he.symm)
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian (maximalIdeal S))
      (show maximalIdeal S ≤ Ring.jacobson S by rw [← Ideal.jacobson_bot];exact maximalIdeal_le_jacobson _)
    rw [pow_two] at hj
    exact he.le.trans (sup_le_sup_left hj _)
  apply parameters_bound t
  rw [← hm]
  exact (maximalIdeal.isMaximal S).isPrime.radical

theorem not_in_square (ha : Hypersurface R A) (hr : x ∈ Reduction.regularPart R A) :
    ¬ (vanishing R A).atPoint x ≤ maximalIdeal (LocalRing R x) ^ 2 := by
  intro hj
  let := ((corollary_2_5 ha.1).2 x).1
  have hx := regularPart_sub ha.2.1 hr
  obtain ⟨n,hn⟩ := regularPart_iff.mp hr
  let p : (vanishing R A).base := ⟨x,(support_vanishing ha.2.1).ge hx⟩
  obtain ⟨t,ht⟩ := Jacobian.lifts _ p ((at_iff p).mp hn)
  have hl : localDim R x ≤ n := parameter_drop t ht hj
  have he := (formula_162 (example_2_31_i ha.1) ha.2.1 hx).2
  rw [ha.2.2 x hx,hn.dimension,Nat.cast_one,add_comm] at he
  rw [← he,← Nat.cast_succ,Nat.cast_le] at hl
  exact Nat.not_succ_le_self n hl

theorem smooth_order (ha : Hypersurface R A) (hr : x ∈ Reduction.regularPart R A)
    {a : LocalRing R x} (ht : (vanishing R A).atPoint x = Ideal.span {a}) :
    pointOrder a = 1 := by
  rw [← Nat.cast_one (R := ℕ∞)]
  refine le_antisymm (le_of_not_gt fun hl ↦ not_in_square ha hr ?_) ?_
  · rw [ht,Ideal.span_singleton_le_iff_mem]
    exact le_pointOrder.mp (next_iff.mpr hl)
  rw [le_pointOrder,pow_one]
  exact generator_nonunit ha.2.1 (regularPart_sub ha.2.1 hr) ht

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
