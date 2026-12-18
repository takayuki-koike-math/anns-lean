module

public import ANNS.ChapterIII.HolomorphicDimension
public import ANNS.ChapterIII.ModelTaylor

/-! # ANNS III.2.52. Lifting a smooth parameter system through a closed immersion -/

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

open scoped Weierstrass

theorem generators (hm : ModeledAt R x d) :
    ∃ t : Fin d → LocalRing R x, maximalIdeal (LocalRing R x) = Ideal.span (range t) := by
  let L := ContinuousLinearEquiv.refl ℂ (H d)
  let e := hm.germs.symm
  refine ⟨e.toRingHom ∘ Weierstrass.coordinate L,?_⟩
  rw [Set.range_comp,← Ideal.map_span,← Weierstrass.maximal_eq_coordinates]
  exact (map_maximalIdeal_of_surjective e.toRingHom e.surjective).symm

theorem lifts (J : DefiningIdeal R) (q : J.base) (hm : ModeledAt J.object q d) :
    ∃ t : Fin d → LocalRing R q.val, maximalIdeal (LocalRing R q.val) =
      Ideal.span (range t) ⊔ J.atPoint q.val := by
  obtain ⟨b,hb⟩ := generators hm
  choose t ht using fun i ↦ J.germRestrict_surjective q (b i)
  have he : J.germRestrict q ∘ t = b := funext ht
  let := J.local_stalk q
  have e : Ideal.map (J.germRestrict q) (Ideal.span (range t)) =
      maximalIdeal (J.presheaf.stalk q) := by
    rw [Ideal.map_span,← Set.range_comp,he]
    exact hb.symm
  refine ⟨t,?_⟩
  have eq := congrArg (Ideal.comap (J.germRestrict q)) e
  rw [Ideal.comap_map_of_surjective _ (J.germRestrict_surjective q),
    ← RingHom.ker_eq_comap_bot,J.germRestrict_ker] at eq
  exact (J.comap_maximalIdeal q).symm.trans eq.symm

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
