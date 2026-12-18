module

public import ANNS.ChapterIII.OpenModelPoint
public import ANNS.ChapterIII.RegularLocus
public import ANNS.ChapterIII.OpenVanishingIdeal
public import ANNS.ChapterIII.ClosedVanishingIdeal

/-! # ANNS III.2.44. Smoothness of a reduced analytic subspace with the dimension specified -/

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

open DefiningIdeal
namespace SmoothLocus

def At (R : LocRingSpC) (A : Set R.space) (x : R.space) (n : ℕ) : Prop :=
  ∃ p : (vanishing R A).base, p.val = x ∧ ModeledAt (vanishing R A).object p n

theorem at_iff (p : (vanishing R A).base) :
    At R A p.val n ↔ ModeledAt (vanishing R A).object p n := by
  refine ⟨fun ⟨q,e,h⟩ ↦ ?_,fun h ↦ ⟨p,rfl,h⟩⟩
  exact (show q = p from Subtype.ext e) ▸ h

theorem regularPart_iff : x ∈ Reduction.regularPart R A ↔ ∃ n, At R A x n := by
  exact ⟨fun ⟨p,⟨n,h⟩,e⟩ ↦ ⟨n,p,e,h⟩,fun ⟨n,p,e,h⟩ ↦ ⟨p,⟨n,h⟩,e⟩⟩

theorem regularPart_sub (h : AnalyticSubset R A) : Reduction.regularPart R A ⊆ A := by
  rintro _ ⟨p,_,rfl⟩
  exact (support_vanishing h).le p.property

theorem matching (i : R ⟶ T) (E : Set T.space) (A : Set R.space)
    (hm : ∀ p, Ideal.map (localMap i p) ((vanishing T E).atPoint (i.val.base p)) =
      (vanishing R A).atPoint p) :
    ClosedChart.Matches (vanishing T E) (vanishing R A) i := by
  intro S f
  rw [vanishes_stalk,vanishes_stalk]
  refine forall_congr' fun p ↦ ?_
  rw [← hm,Ideal.map_le_iff_le_comap]
  refine iff_of_eq (congrArg ((vanishing T E).atPoint (i.val.base (f.val.base p)) ≤ ·) ?_)
  apply Ideal.ext
  intro z
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change _ ↔ (f ≫ i).val.stalkMap p z = 0
  rw [LocRingSpC.comp_stalk]
  rfl

theorem open_matches (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val] (E : Set T.space) :
    ClosedChart.Matches (vanishing T E) (vanishing R (i.val.base ⁻¹' E)) i :=
  matching i E _ (map_open i E)

theorem closed_matches (J : DefiningIdeal R) (E : Set J.base) :
    ClosedChart.Matches (vanishing R (J.j '' E)) (vanishing J.object E) J.inclusionMap :=
  matching J.inclusionMap _ _ (map_closed J E)

end SmoothLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
