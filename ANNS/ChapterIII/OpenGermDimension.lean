module

public import ANNS.ChapterIII.AnalyticGermTest
public import ANNS.ChapterIII.DimensionReduction
public import ANNS.ChapterIII.OpenVanishingIdeal

/-! # ANNS III.2.44. Comparison of reduced germ rings on open charts -/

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

open LocRingSpC
variable (i : R ⟶ T) [hi : LocallyRingedSpace.IsOpenImmersion i.val] (x : R.space)
    (E F : Set T.space)

def openRing :
    (LocalRing T (i.val.base x) ⧸ germIdeal T (i.val.base x) (setGerm T (i.val.base x) E)) ≃+*
      (LocalRing R x ⧸ germIdeal R x (setGerm R x (i.val.base ⁻¹' E))) :=
  Ideal.quotientEquiv _ _ (openStalk i x) (map_open i E x).symm

theorem open_dimension :
    Dimension.ofGerm T (i.val.base x) (setGerm T (i.val.base x) E) =
      Dimension.ofGerm R x (setGerm R x (i.val.base ⁻¹' E)) :=
  ringKrullDim_eq_of_ringEquiv (openRing i x E)

theorem prime_equiv {A B : Type} [CommRing A] [CommRing B] {P : Ideal A} {Q : Ideal B}
    (e : (A ⧸ P) ≃+* (B ⧸ Q)) : P.IsPrime ↔ Q.IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime,← Ideal.Quotient.isDomain_iff_prime]
  exact ⟨fun _ ↦ Function.Injective.isDomain e.symm e.symm.injective,
    fun _ ↦ Function.Injective.isDomain e e.injective⟩

theorem open_irreducible (hR : IsComplexSpace R) (hT : IsComplexSpace T)
    (h : Irreducible T (i.val.base x) (setGerm T (i.val.base x) E)) :
    Irreducible R x (setGerm R x (i.val.base ⁻¹' E)) :=
  of_prime hR (Analytic.preimage i h.1) ((prime_equiv (openRing i x E)).mp (h.prime hT))

theorem open_le :
    setGerm T (i.val.base x) E ≤ setGerm T (i.val.base x) F ↔
    setGerm R x (i.val.base ⁻¹' E) ≤ setGerm R x (i.val.base ⁻¹' F) := by
  have he : Filter.map i.val.base (𝓝 x) = 𝓝 (i.val.base x) := hi.base_open.map_nhds_eq x
  rw [set_le,set_le,← he]
  exact Filter.eventually_map

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
