module

public import ANNS.ChapterIII.GermProbe

/-! # ANNS III.2.70. Locality of the test homomorphism and bounds on one-dimensional orders. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Atlas Oka ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {D W : Opens X}

namespace TestMap

open IsLocalRing Oka.HolGerm
open scoped Weierstrass

variable (a : TestMap M p V)

theorem probe_value (z : LocalRing M.object p) :
    HolGerm.value (a.probe z) = M.object.germValue p z := by
  obtain ⟨U,hu,s,rfl⟩ := M.object.space.presheaf.exists_germ_eq z
  rw [a.probe_germ (D := U) hu s]
  change Atlas.extend (show M.Ring U from s) (a.fn 0) = _
  rw [a.zero,show Atlas.extend (show M.Ring U from s) p = s.val ⟨p,hu⟩ from
    extend_eq (show M.Ring U from s) ⟨p,hu⟩]
  exact (Atlas.value (show M.Ring U from s) ⟨p,hu⟩).symm

theorem max_map [FiniteDimensional ℂ V] :
    Ideal.map a.probe (maximalIdeal (LocalRing M.object p)) ≤ maximalIdeal (HolGerm V) := by
  rw [Weierstrass.maximal_eq_ker,Ideal.map_le_iff_le_comap]
  intro z hz
  change HolGerm.value (a.probe z) = 0
  exact (a.probe_value z).trans ((M.object.germValue_eq_zero p z).mpr hz)

theorem arc_order (b : TestMap M p ℂ) {Z : Set X} (hz : p ∈ Z)
    {z : LocalRing M.object p} (h : z ∈ (vanishing M.object Z).atPoint p ^ m) :
    (m : ℕ∞) ≤ pointOrder (b.probe z) := by
  rw [le_pointOrder]
  have hm := Ideal.mem_map_of_mem b.probe (pow_le_pow_left' (at_zero hz) m h)
  rw [Ideal.map_pow] at hm
  exact (pow_le_pow_left' b.max_map m) hm

end TestMap

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
