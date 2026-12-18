module

public import ANNS.ChapterIII.PureDimension

/-! # ANNS III.2.40. A nonzero local equation in a manifold drops the dimension by one -/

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

namespace Dimension

open Branches
open scoped ENat

theorem quotient_radical_dim {S : Type} [CommRing S] (I : Ideal S) :
    ringKrullDim (S ⧸ I.radical) = ringKrullDim (S ⧸ I) := by
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have he : RingHom.ker q = I := Ideal.mk_ker
  have e : Ideal.map q I = ⊥ := eq_bot_iff.mpr (Ideal.map_le_iff_le_comap.mpr he.ge)
  have hm : Ideal.map q I.radical = (⊥ : Ideal (S ⧸ I)).radical := by
    rw [Ideal.map_radical_of_surjective hq he.le,e]
  let f : S ⧸ I.radical →+* ((S ⧸ I) ⧸ (⊥ : Ideal (S ⧸ I)).radical) :=
    Ideal.Quotient.lift I.radical ((Ideal.Quotient.mk _).comp q)
      (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        ((Ideal.map_le_iff_le_comap.mp hm.le) ha))
  have hf : Function.Surjective f :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.mk_surjective.comp hq)
  exact le_antisymm (quotient_anti S Ideal.le_radical)
    ((quotient_nil _).le.trans (ringKrullDim_le_of_surjective f hf))

theorem hypersurface (h : ModeledAt R x n) (a : LocalRing R x)
    (ha : a ≠ 0) (he : R.germValue x a = 0) :
    ringKrullDim (LocalRing R x ⧸ Ideal.span {a}) + 1 = n := by
  obtain ⟨P,_⟩ := h.patch
  have := P.noetherian
  have := P.domain
  have hreg := mem_nonZeroDivisors_of_ne_zero ha
  exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    hreg ((R.germValue_eq_zero x a).mp he)).trans (smooth h)

theorem hypersurface_germ (hR : IsComplexSpace R) (h : ModeledAt R x n)
    (a : LocalRing R x) (ha : a ≠ 0) (he : R.germValue x a = 0) :
    ofGerm R x (zeroGerm hR (Ideal.span {a})) + 1 = n := by
  rw [ofGerm,theorem_2_37,quotient_radical_dim]
  exact hypersurface h a ha he

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
