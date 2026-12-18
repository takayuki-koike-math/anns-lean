module

public import ANNS.ChapterIII.SpaceAnalyticSet
public import ANNS.ChapterIII.IdealGenerators

/-! # ANNS III.2.163. Extension of a finite tuple and comparison of its generated ideals on an open image -/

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

open LocRingSpC LocallyRingedSpace.IsOpenImmersion

variable (f : R ⟶ T) [hf : LocallyRingedSpace.IsOpenImmersion f.val]

theorem extend_germ (s : Sections R.space U) (hx : x ∈ U) :
    openStalk f x (germAt T (U := imageOpen f U) (x := f.val.base x)
      ⟨x,hx,rfl⟩ (LocRingSpC.extend f U s)) = germAt R hx s := by
  let k : (Opens.map f.val.base).obj (imageOpen f U) ≤ U :=
    fun _ ⟨w,hw,e⟩ ↦ hf.base_open.injective e ▸ hw
  have hh : f.val.c.app (op (imageOpen f U)) (LocRingSpC.extend f U s) =
      R.space.presheaf.map (homOfLE k).op s :=
    ConcreteCategory.congr_hom (invApp_app f.val U) s
  refine (PresheafedSpace.stalkMap_germ_apply f.val.toHom _ x
    (show f.val.base x ∈ imageOpen f U from ⟨x,hx,rfl⟩) (LocRingSpC.extend f U s)).trans ?_
  have hx' : x ∈ (Opens.map f.val.base).obj (imageOpen f U) := ⟨x,hx,rfl⟩
  exact (congrArg (germAt R hx') hh).trans (germAt_res (R := R) k hx' s)

theorem map_generated (s : Fin n → Sections R.space U) (hx : x ∈ U) :
    Ideal.map (localMap f x)
      (generatedAt (R := T) (U := imageOpen f U) (x := f.val.base x)
        (fun i ↦ LocRingSpC.extend f U (s i)) ⟨x,hx,rfl⟩) =
      generatedAt (R := R) s hx := by
  rw [generatedAt,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun t ↦ Ideal.span (Set.range t)) (funext fun i ↦ extend_germ f (s i) hx)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
