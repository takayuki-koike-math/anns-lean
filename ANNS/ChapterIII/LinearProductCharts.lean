module

public import ANNS.ChapterIII.AtlasLinearMaps
public import ANNS.ChapterIII.ComplexBundles

/-! # ANNS III.2. A criterion on linear changes of local product coordinates -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Bundle Atlas

namespace BundleAtlas

variable {ι : Type} {proj : Z → X} {A : Atlas X}
    {u v : Trivialization (H n) proj} {x : X}

def Acts (u v : Trivialization (H n) proj) (L : X → H n →L[ℂ] H n) : Prop :=
  ∀ x ∈ u.baseSet ∩ v.baseSet, ∀ w : H n,
    v (u.toOpenPartialHomeomorph.symm (x,w)) = (x,L x w)

variable {L : X → H n →L[ℂ] H n}

theorem Acts.eq_near (h : Acts u v L) (hx : x ∈ u.baseSet ∩ v.baseSet) (w : H n) :
    (v ∘ u.toOpenPartialHomeomorph.symm) =ᶠ[𝓝 (x,w)] (fun z ↦ (z.1,L z.1 z.2)) := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((u.open_baseSet.inter v.open_baseSet).mem_nhds hx)] with z hz
  exact h z.1 hz z.2

theorem Acts.compatible (h : Acts u v L) (hg : ∀ p ∈ u.baseSet ∩ v.baseSet, A.Good L p) :
    Descent.Compatible (A.prod (plain n)) u.toOpenPartialHomeomorph v.toOpenPartialHomeomorph := by
  intro z hz
  have hp : (u z).1 ∈ u.baseSet ∩ v.baseSet := by
    rw [u.coe_fst' (u.mem_source.mp hz.1)]
    exact ⟨u.mem_source.mp hz.1,v.mem_source.mp hz.2⟩
  exact (product_action (hg _ hp) (u z).2).congr (h.eq_near hp _).symm

theorem Acts.recover (h : Acts u v L)
    (hc : Descent.Compatible (A.prod (plain n)) u.toOpenPartialHomeomorph v.toOpenPartialHomeomorph)
    (hx : x ∈ u.baseSet ∩ v.baseSet) (w : H n) :
    A.Good (fun p ↦ L p w) x := by
  let z := u.toOpenPartialHomeomorph.symm (x,w)
  have h1 : proj z = x := u.proj_symm_apply' hx.1
  have h2 : z ∈ u.source ∩ v.source := by
    rw [u.source_eq,v.source_eq]
    change proj z ∈ u.baseSet ∩ v.baseSet
    rwa [h1]
  have hr := hc z h2
  have he : u.toOpenPartialHomeomorph z = (x,w) := u.apply_symm_apply' hx.1
  rw [he] at hr
  have hw : A.RegularAt (plain n) (fun _ ↦ w) x := regular_plain.mpr analyticAt_const
  have hp := (hr.congr (h.eq_near hx w)).comp (F := fun z ↦ (z,w)) ((identity A x).pair hw)
  exact regular_plain.mp ((snd A (plain n) _).comp hp)

end BundleAtlas

end ANNS.ChapterIII.ComplexGeometry
