module

public import ANNS.ChapterIII.StalkModel
public import ANNS.ChapterIII.HypersurfaceDimension
public import ANNS.ChapterIII.SmoothSubspace

/-! # ANNS III.2.52. Dimension forces equality inside a smooth germ -/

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

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

theorem dimension_drop {B : Type} [CommRing B] {I J : Ideal B} [I.IsPrime] (h : I < J) :
    ringKrullDim (B ⧸ J) + 1 ≤ ringKrullDim (B ⧸ I) := by
  obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt h
  have hne : Ideal.Quotient.mk I x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le)
    (Ideal.Quotient.factor_surjective h.le) (mem_nonZeroDivisors_of_ne_zero hne)
    (show Ideal.Quotient.mk J x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx)

theorem contained (J : DefiningIdeal R) (q : J.base) (hf : J.FiniteAt q.val)
    (hm : SmoothLocus.At R A q.val d) (ha : (vanishing R A).FiniteAt q.val)
    (he : (vanishing R A).atPoint q.val ≤ J.atPoint q.val) :
    localDim J.object q ≤ d ∧ (localDim J.object q = d → ModeledAt J.object q d) := by
  obtain ⟨p,ep,hp⟩ := hm
  let I := vanishing R A
  have hI : ringKrullDim (LocalRing R q.val ⧸ I.atPoint q.val) = d := by
    rw [← ep]
    exact (ringKrullDim_eq_of_ringEquiv (I.stalkQuotient p)).trans (smooth hp)
  have hJ : ringKrullDim (LocalRing R q.val ⧸ J.atPoint q.val) = localDim J.object q :=
    ringKrullDim_eq_of_ringEquiv (J.stalkQuotient q)
  refine ⟨hJ.ge.trans ((quotient_anti _ he).trans hI.le),fun hd ↦ ?_⟩
  refine StalkComparison.of_eq J I q p ep.symm hf ha ?_ hp
  by_contra hn
  have hh : I.atPoint q.val < J.atPoint q.val := lt_of_le_of_ne he (Ne.symm hn)
  have hi : (I.atPoint q.val).IsPrime := by
    rw [← ep,← I.germRestrict_ker p]
    obtain ⟨P,_⟩ := hp.patch
    let : IsDomain (I.presheaf.stalk p) := P.domain
    exact RingHom.ker_isPrime _
  have hc := dimension_drop hh
  rw [hJ,hd,hI,← Nat.cast_succ] at hc
  have : d + 1 ≤ d := by exact_mod_cast hc
  omega

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
