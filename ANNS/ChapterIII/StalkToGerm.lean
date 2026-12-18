module

public import ANNS.ChapterIII.SectionToGerm

/-! # ANNS III.2.31. Explicit germ equivalence on a Euclidean atlas at the origin -/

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

namespace EuclideanGerm

open Atlas Oka

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Atlas E}
    {D W : Opens E} (h : ∀ f : E → ℂ, A.Good f 0 ↔ AnalyticAt ℂ f 0)

theorem toGerm_injective : Function.Injective (toGerm h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨D,hp,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  rw [toGerm_germ (A := A) h (D := D) hp s] at hz
  have he : Atlas.extend (show A.Ring D from s) =ᶠ[𝓝 (0:E)] fun _ ↦ 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val hz)
  obtain ⟨W,hw,ho,h0⟩ := eventually_nhds_iff.mp he
  let U : Opens E := D ⊓ ⟨W,ho⟩
  let i : U ⟶ D := homOfLE inf_le_left
  have hi : (0:E) ∈ U := ⟨hp,h0⟩
  have hs : A.object.space.presheaf.map i.op s = 0 := by
    apply Subtype.ext
    funext x
    exact (extend_at (A := A) (D := D) s x.property.1).symm.trans (hw x.val x.property.2)
  exact (A.object.space.presheaf.germ_res_apply i (0:E) hi s).symm.trans
    ((congrArg (A.object.space.presheaf.germ U (0:E) hi) hs).trans
      (map_zero (A.object.space.presheaf.germ U (0:E) hi).hom))

theorem toGerm_surjective : Function.Surjective (toGerm h) := by
  intro z
  obtain ⟨f,hf,e⟩ := z.property
  obtain ⟨W,hw,ho,h0⟩ := eventually_nhds_iff.mp ((h f).mpr hf).near
  let D : Opens E := ⟨W,ho⟩
  let s := A.ofGood D f hw
  exact ⟨A.object.space.presheaf.germ D (0:E) h0 s,
    (toGerm_fun h h0 s f hf (fun _ ↦ rfl)).trans (Subtype.ext e)⟩

def equivalence : LocalRing A.object (0:E) ≃+* HolGerm E :=
  RingEquiv.ofBijective (toGerm h) ⟨toGerm_injective h,toGerm_surjective h⟩

theorem equivalence_germ (hp : (0:E) ∈ D) (s : A.Ring D) (f : E → ℂ)
    (hf : AnalyticAt ℂ f 0) (he : ∀ z : D, s.val z = f z.val) :
    equivalence h (A.object.space.presheaf.germ D (0:E) hp s) = HolGerm.ofFun f hf :=
  toGerm_fun h hp s f hf he

end EuclideanGerm

end ANNS.ChapterIII.ComplexGeometry
