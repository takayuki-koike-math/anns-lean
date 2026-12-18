module

public import ANNS.ChapterIII.OpenGermGenerators
public import ANNS.ChapterIII.VanishingImage

/-! # ANNS III.2.163. Transferring generators on a chart back to the original space -/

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

open LocRingSpC

variable (f : R ⟶ T) [hf : LocallyRingedSpace.IsOpenImmersion f.val] (E : Set T.space)

theorem map_open (p : R.space) :
    Ideal.map (localMap f p) ((vanishing T E).atPoint (f.val.base p)) =
      (vanishing R (f.val.base ⁻¹' E)).atPoint p :=
  vanishing_map f hf.base_open.isEmbedding (fun _ ↦ Iff.rfl) p
    ((hf.base_open.isOpen_range.eventually_mem (Set.mem_range_self p)).mono
      (fun _ hy _ ↦ hy)) (openStalk f p).surjective

theorem open_finite (p : R.space)
    (h : (vanishing R (f.val.base ⁻¹' E)).FiniteAt p) :
    (vanishing T E).FiniteAt (f.val.base p) := by
  obtain ⟨U,hp,n,s,hs⟩ := h
  refine ⟨imageOpen f U,⟨p,hp,rfl⟩,n,fun i ↦ LocRingSpC.extend f U (s i),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  let a := openStalk f y
  let q := localMap f y
  have e : Function.Bijective q := a.bijective
  have inj : Function.Injective (Ideal.map q) :=
    Function.LeftInverse.injective (g := Ideal.comap q)
      fun J ↦ J.comap_map_of_bijective q e
  exact inj ((map_open f E y).trans ((hs y hy).trans (map_generated f s hy).symm))

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
