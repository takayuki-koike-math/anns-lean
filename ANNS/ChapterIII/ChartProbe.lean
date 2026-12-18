module

public import ANNS.ChapterIII.ProbeMaximal

/-! # ANNS III.2.70. The centered chart identifies the intrinsic local ring with ordinary holomorphic germs. -/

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

open PointBlowup

variable (c : Center M p n)

def chartProbe : TestMap M p (H (n+1)) where
  fn := c.e.symm
  zero := c.origin
  continuous := c.e.continuousAt_symm c.target
  good f hf := by
    have h := (good_iff c.admitted c.mem).mp hf
    change AnalyticAt ℂ (f ∘ c.e.symm) (c.e p) at h
    rwa [c.zero] at h

theorem chart_injective : Function.Injective (chartProbe c).probe := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨D,hp,s,rfl⟩ := M.object.space.presheaf.exists_germ_eq z
  rw [TestMap.probe_germ _ (D := D) hp s] at hz
  have he : (Atlas.extend (show M.Ring D from s) ∘ c.e.symm) =ᶠ[𝓝 (0:H (n+1))] fun _ ↦ 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val hz)
  rw [← c.zero] at he
  have h : Atlas.extend (show M.Ring D from s) =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(c.e.continuousAt c.mem).eventually he,
      c.e.eventually_left_inverse c.mem] with y hy hi
    simpa only [Function.comp_apply,hi] using hy
  obtain ⟨W,hw,ho,h0⟩ := eventually_nhds_iff.mp h
  let U : Opens X := D ⊓ ⟨W,ho⟩
  let i : U ⟶ D := homOfLE inf_le_left
  have hi : p ∈ U := ⟨hp,h0⟩
  have hs : M.object.space.presheaf.map i.op s = 0 := by
    apply Subtype.ext
    funext x
    exact (extend_eq (show M.Ring D from s) ⟨x.val,x.property.1⟩).symm.trans (hw x.val x.property.2)
  exact (M.object.space.presheaf.germ_res_apply i p hi s).symm.trans
    ((congrArg (M.object.space.presheaf.germ U p hi) hs).trans
      (map_zero (M.object.space.presheaf.germ U p hi).hom))

theorem chart_surjective : Function.Surjective (chartProbe c).probe := by
  intro z
  obtain ⟨f,hf,e⟩ := z.property
  have hg : M.Good (f ∘ c.e) p :=
    (c.good c.mem).postcomp (by rw [c.zero]; exact hf)
  obtain ⟨W,hw,ho,hp⟩ := eventually_nhds_iff.mp hg.near
  let D : Opens X := ⟨W,ho⟩
  let s := M.ofGood D _ hw
  refine ⟨germAt M.object (U := D) hp s,?_⟩
  rw [TestMap.probe_germ _ (D := D) hp s]
  apply Subtype.ext
  refine Eq.trans ?_ e
  apply Germ.coe_eq.mpr
  filter_upwards [(chartProbe c).near (D := D) hp,
    c.e.open_target.eventually_mem c.target] with y hy ht
  exact ((chartProbe c).at_value s hy).trans (congrArg f (c.e.right_inv ht))

def chartEquiv : LocalRing M.object p ≃+* HolGerm (H (n+1)) :=
  RingEquiv.ofBijective (chartProbe c).probe ⟨chart_injective c,chart_surjective c⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
