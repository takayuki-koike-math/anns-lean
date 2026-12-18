module

public import ANNS.ChapterIII.DomainRepresentatives
public import ANNS.ChapterIII.AnalyticSetGerms
public import Oka.Reduced

/-! # ANNS III.2.43. Model functions on arbitrarily small open neighbourhoods and their germs -/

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

namespace Euclidean

open Atlas Oka.AnalyticSheaf
open scoped HolStalk

variable {p : D} {S Y : Set D} {W : Opens D}

def extend (W : Opens D) (s : Sections (model D).space W) : H n → ℂ :=
  functionOfSection D W ((domainSections D W).symm s)

theorem analytic (hp : p ∈ W) (s : Sections (model D).space W) :
    AnalyticAt ℂ (extend W s) p.val :=
  functionOfSection_analytic D W _ p.val ⟨p,hp,rfl⟩

theorem value (hp : p ∈ W) (s : Sections (model D).space W) :
    extend W s p.val = (model D).value (U := W) ⟨p,hp⟩ s := by
  let t := (domainSections D W).symm s
  refine (functionOfSection_value D W t ⟨p,hp⟩).trans ?_
  refine (Atlas.value (A := domain D) (W := W) (domainSections D W t) ⟨p,hp⟩).symm.trans ?_
  exact congrArg ((model D).value (U := W) ⟨p,hp⟩) ((domainSections D W).apply_symm_apply s)

theorem atPoint (hp : p ∈ W) (s : Sections (model D).space W) :
    center p (germAt (model D) hp s) =
      Oka.germAt (extend W s) p.val (analytic hp s) := by
  let t := (domainSections D W).symm s
  have he : s = domainSections D W t := ((domainSections D W).apply_symm_apply _).symm
  calc
    _ = center p (germAt (model D) hp (domainSections D W t)) :=
      congrArg _ (congrArg (germAt (model D) hp) he)
    _ = _ := by
      change Holomorphic.stalkEquiv p ((domainStalk p).symm
        ((model D).space.presheaf.germ W p hp _)) = _
      rw [← domainStalk_germ,RingEquiv.symm_apply_apply,Holomorphic.stalkEquiv_germ]
      exact Holomorphic.sectionAt_apply _ _

theorem eventually_ambient (p : D) {P : H n → Prop} :
    (∀ᶠ y in 𝓝 p.val, P y) ↔ ∀ᶠ y in 𝓝 p, P y.val := by
  rw [← D.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p,Filter.eventually_map]
  rfl

theorem image_mem (y : D) : y.val ∈ Subtype.val '' S ↔ y ∈ S :=
  Subtype.val_injective.mem_set_image

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
