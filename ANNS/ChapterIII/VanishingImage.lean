module

public import ANNS.ChapterIII.SpaceAnalyticSet
public import ANNS.ChapterIII.IdealGenerators

/-! # ANNS III.2.163. Transporting a full vanishing ideal along an embedding surjective on stalks -/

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

variable (f : R ⟶ T) (hf : Topology.IsEmbedding f.val.base)
    {E : Set T.space} (he : ∀ y, f.val.base y ∈ E ↔ y ∈ A) (p : R.space)
    (h : ∀ᶠ z in 𝓝 (f.val.base p), z ∈ E → z ∈ Set.range f.val.base)

include h hf he in
theorem vanishing_reflect (z : LocalRing T (f.val.base p))
    (hz : f.val.stalkMap p z ∈ (vanishing R A).atPoint p) :
    z ∈ (vanishing T E).atPoint (f.val.base p) := by
  obtain ⟨V,hv,s,rfl⟩ := T.space.presheaf.exists_germ_eq z
  have hg : germAt R (U := (Opens.map f.val.base).obj V) (x := p) hv
      (f.val.c.app (op V) s) ∈ (vanishing R A).atPoint p := by
    exact (PresheafedSpace.stalkMap_germ_apply f.val.toHom V p hv s) ▸ hz
  have hu := (vanishing_germ _ _).mp hg
  rw [hf.isInducing.nhds_eq_comap] at hu
  apply (vanishing_germ hv s).mpr
  filter_upwards [eventually_comap.mp hu,h] with y hy hy' hV hE
  obtain ⟨a,rfl⟩ := hy' hE
  exact (LocRingSpC.remark_3_95 f (V := V) ⟨a,hV⟩ s).symm.trans
    (hy a rfl hV ((he a).mp hE))

include h hf he in
theorem vanishing_map (hs : Function.Surjective (f.val.stalkMap p)) :
    Ideal.map (localMap f p) ((vanishing T E).atPoint (f.val.base p)) =
      (vanishing R A).atPoint p := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    exact ((vanishing R A).pulls_germs (vanishing T E) f).mp
      (vanishing_pull f fun y h ↦ (he y).mpr h) p
  intro z hz
  obtain ⟨u,rfl⟩ := hs z
  exact Ideal.mem_map_of_mem _ (vanishing_reflect f hf he p h u hz)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
