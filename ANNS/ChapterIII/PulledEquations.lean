module

public import ANNS.ChapterIII.VanishesStalk

/-! # ANNS III.2.31. Local equations pulled back along a map into the ambient open set -/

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

namespace ClosedChart

variable {S L : LocRingSpC} (J : DefiningIdeal R) (K : DefiningIdeal S) (i : S ⟶ R)

def Matches : Prop := ∀ ⦃T : LocRingSpC⦄ (u : T ⟶ S), K.Vanishes u ↔ J.Vanishes (u ≫ i)

variable (hi : ∀ p : S.space, i.val.base p ∈ U)

def pull (t : Sections R.space U) : Sections S.space ⊤ :=
  S.space.presheaf.map (homOfLE (show (⊤ : Opens S.space) ≤ (Opens.map i.val.base).obj U from
    fun p _ ↦ hi p)).op (i.val.c.app (op U) t)

theorem germ_pull (t : Sections R.space U) (p : S.space) :
    S.space.presheaf.germ ⊤ p trivial (pull i hi t) =
      i.val.stalkMap p (R.space.presheaf.germ U _ (hi p) t) := by
  unfold pull
  rw [S.space.presheaf.germ_res_apply]
  exact (PresheafedSpace.stalkMap_germ_apply i.val.toHom U p (hi p) t).symm

variable (s : Fin n → Sec J.asModule U)

def modelIdeal : DefiningIdeal S :=
  DefiningIdeal.generated (R := S) (fun k ↦ pull i hi (s k).val)

theorem matching (hs : Spans J.asModule s) : Matches J (modelIdeal J i hi s) i := by
  intro T u
  unfold modelIdeal
  rw [DefiningIdeal.vanishes_generated,J.vanishes_generators _ s hs (fun p ↦ hi (u.val.base p))]
  refine forall_congr' fun p ↦ forall_congr' fun k ↦ ?_
  rw [LocRingSpC.comp_stalk,germ_pull]
  rfl

theorem coherent (h : CoherentRing (structureSheaf S)) : (modelIdeal J i hi s).IsCoherent :=
  DefiningIdeal.generated_coherent _ h

end ClosedChart

end ANNS.ChapterIII.ComplexGeometry
