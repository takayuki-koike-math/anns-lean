module

public import ANNS.ChapterIII.SpaceCoherence
public import ANNS.ChapterIII.JointEquations

/-! # ANNS III.2.36. Restricting the first quotient along an ambient open immersion -/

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

namespace IteratedQuotient

open LocalCoordinates

variable {S : LocRingSpC}

variable (I : DefiningIdeal R) (a : S ⟶ R) [ha : LocallyRingedSpace.IsOpenImmersion a.val]
    (g : Fin n → Sections R.space V) (hv : ∀ y : S.space, a.val.base y ∈ V)
    (hg : ∀ y (hy : y ∈ V), I.atPoint y =
      Ideal.span (Set.range fun k ↦ QuotientCoherence.germAt R hy (g k)))

open ClosedChart

def lifted (f : Fin m → Sections R.space V) : Fin m → Sections S.space ⊤ :=
  fun i ↦ ClosedChart.pull a hv (f i)

abbrev first := equations (R := S) (lifted a hv g)

omit [LocallyRingedSpace.IsOpenImmersion a.val] in
include hg in
theorem first_matches : Matches I (first a g hv) a := by
  intro T u
  rw [first,equations,DefiningIdeal.vanishes_generated,I.vanishes_stalk]
  refine forall_congr' fun p ↦ ?_
  let y := u.val.base p
  have h : (u ≫ a).val.base p ∈ V := hv y
  rw [hg _ h,Ideal.span_le,Set.range_subset_iff,LocRingSpC.comp_stalk]
  refine forall_congr' fun k ↦ ?_
  unfold lifted
  rw [germ_pull]
  rfl

def toFirst : (first a g hv).object ⟶ I.object :=
  fromModel I (first a g hv) a (first_matches I a g hv hg)

omit ha in
theorem toFirst_comp : toFirst I a g hv hg ≫ I.inclusionMap =
    (first a g hv).inclusionMap ≫ a :=
  fromModel_comp I (first a g hv) a _

theorem toFirst_open : LocallyRingedSpace.IsOpenImmersion (toFirst I a g hv hg).val := by
  unfold toFirst
  rw [← backward_comp]
  let e := ClosedChart.iso I (first a g hv) a (first_matches I a g hv hg)
  let := OpenLift.incl_open I.object (window I a)
  change LocallyRingedSpace.IsOpenImmersion
    ((LocRingSpC.forget.mapIso e).inv ≫ (LocRingSpC.inclusion I.object (window I a)).val)
  infer_instance

theorem toFirst_range : Set.range (toFirst I a g hv hg).val.base =
    (window I a : Set I.object.space) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← OpenLift.incl_range]
    exact model_range I (first a g hv) a _
  intro p hp
  let e := ClosedChart.iso I (first a g hv) a (first_matches I a g hv hg)
  let z : window I a := ⟨p,hp⟩
  have he : e.hom ≫ toFirst I a g hv hg = incl I a := by
    unfold toFirst
    rw [← backward_comp]
    change e.hom ≫ e.inv ≫ _ = _
    rw [e.hom_inv_id_assoc]
  exact ⟨e.hom.val.base z,congrArg (fun u : subset I a ⟶ I.object ↦ u.val.base z) he⟩

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
