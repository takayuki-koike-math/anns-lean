module

public import ANNS.ChapterIII.ManifoldQuotients

/-! # ANNS III.2.33. Pulling back ideals and inducing maps of closed subspaces -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

variable (K : DefiningIdeal T) (F : R ⟶ T)

/-- Ambient inverse images of local defining equations must vanish as sections on the source. -/
def Pulls : Prop :=
  ∀ (V : Opens T.space) (s : Sections T.space V), s ∈ K.onOpen V →
    F.val.c.app (op V) s ∈ J.onOpen ((Opens.map F.val.base).obj V)

theorem pulls_iff : J.Pulls K F ↔ K.Vanishes (J.inclusionMap ≫ F) := by
  apply forall_congr'
  intro V
  apply forall_congr'
  intro s
  exact imp_congr_right fun _ ↦ (J.kernel_iff (F.val.c.app (op V) s)).symm

theorem induces_iff :
    J.Pulls K F ↔ ∃! f : J.object ⟶ K.object, f ≫ K.inclusionMap = J.inclusionMap ≫ F :=
  (J.pulls_iff K F).trans (K.universal _)

variable (h : J.Pulls K F)

def induced : J.object ⟶ K.object := K.lift _ ((J.pulls_iff K F).mp h)

theorem induced_comp : J.induced K F h ≫ K.inclusionMap = J.inclusionMap ≫ F :=
  K.lift_comp _ _

theorem induced_base (p : J.base) :
    K.j ((J.induced K F h).val.base p) = F.val.base p.val :=
  congrArg (fun g : J.object ⟶ T ↦ g.val.base p) (J.induced_comp K F h)

theorem induced_global (s : Sections T.space ⊤) :
    (J.induced K F h).val.c.app (op ⊤) (K.restriction ⊤ s) =
      J.restriction ⊤ (F.val.c.app (op ⊤) s) :=
  congrArg (fun g : J.object ⟶ T ↦ (show Sections J.object.space ⊤ from
    g.val.c.app (op ⊤) s)) (J.induced_comp K F h)

theorem pulls_germs :
    J.Pulls K F ↔ ∀ p : R.space, ∀ z ∈ K.atPoint (F.val.base p),
      F.val.stalkMap p z ∈ J.atPoint p := by
  rw [pulls_iff,K.vanishes_stalk]
  constructor
  · intro ht p z hz
    by_cases hp : p ∈ J.support
    · have e := ht ⟨p,hp⟩ hz
      rw [LocRingSpC.comp_stalk] at e
      exact (J.germRestrict_ker ⟨p,hp⟩).le e
    rw [J.off_support hp]
    exact Submodule.mem_top
  intro ht p z hz
  rw [LocRingSpC.comp_stalk]
  exact (J.germRestrict_ker p).ge (ht p.val z hz)

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
