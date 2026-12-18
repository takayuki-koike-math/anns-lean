module

public import ANNS.ChapterIII.ClosedGermImage

/-! # ANNS III.2.44. Reduced germ rings and dimension in an ambient space -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

variable (K : DefiningIdeal R) (p : K.base) (E : Set K.base)

theorem closed_comap :
    Ideal.comap (K.germRestrict p) ((vanishing K.object E).atPoint p) =
    (vanishing R (K.j '' E)).atPoint p := by
  rw [← map_closed,Ideal.comap_map_of_surjective _ (K.germRestrict_surjective p),
    ← RingHom.ker_eq_comap_bot,sup_eq_left,K.germRestrict_ker]
  exact (supported _ _).trans (vanishing_le (Eventually.of_forall fun _ ⟨y,_,h⟩ ↦ h ▸ y.property))

def closedRing :
    (LocalRing R p.val ⧸ germIdeal R p.val (setGerm R p.val (K.j '' E))) ≃+*
      (LocalRing K.object p ⧸ germIdeal K.object p (setGerm K.object p E)) := by
  let I := (vanishing K.object E).atPoint p
  let f := (Ideal.Quotient.mk I).comp (K.germRestrict p)
  have hf : Function.Surjective f := (Ideal.Quotient.mk_surjective (I := I)).comp
    (K.germRestrict_surjective p)
  have e : RingHom.ker f = (vanishing R (K.j '' E)).atPoint p := by
    rw [← closed_comap]
    apply Ideal.ext
    intro z
    rw [RingHom.mem_ker,Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact (Ideal.quotEquivOfEq e.symm).trans (RingHom.quotientKerEquivOfSurjective hf)

theorem closed_dimension :
    Dimension.ofGerm R p.val (setGerm R p.val (K.j '' E)) =
      Dimension.ofGerm K.object p (setGerm K.object p E) :=
  ringKrullDim_eq_of_ringEquiv (closedRing K p E)

theorem closed_irreducible (hR : IsComplexSpace R) (hk : IsComplexSpace K.object)
    (hK : LocallyFinitelyGenerated K.asModule) (h : Irreducible K.object p (setGerm K.object p E)) :
    Irreducible R p.val (setGerm R p.val (K.j '' E)) :=
  of_prime hR (closed_analytic K hK h.1) ((prime_equiv (closedRing K p E)).mpr (h.prime hk))

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
