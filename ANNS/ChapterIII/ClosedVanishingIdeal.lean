module

public import ANNS.ChapterIII.VanishingImage

/-! # ANNS III.2.163. Oka's generators on the ambient chart descend to the full ideal on the quotient -/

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

variable (J : DefiningIdeal R) (E : Set J.base)

theorem map_closed (p : J.base) :
    Ideal.map (J.germRestrict p) ((vanishing R (J.j '' E)).atPoint p.val) =
    (vanishing J.object E).atPoint p :=
  vanishing_map J.inclusionMap J.inclusion_closed.isEmbedding
    (A := E) (E := J.j '' E) (fun y ↦
      ⟨fun ⟨z,hz,e⟩ ↦ (show z = y from Subtype.ext e) ▸ hz,fun hy ↦ ⟨y,hy,rfl⟩⟩)
    p (Eventually.of_forall fun _ ⟨z,_,e⟩ ↦ ⟨z,e⟩)
    (J.germRestrict_surjective p)

theorem restrict_finite (h : LocallyFinitelyGenerated (vanishing R (J.j '' E)).asModule) :
    LocallyFinitelyGenerated (vanishing J.object E).asModule := by
  apply (DefiningIdeal.finite_iff _).mpr
  intro p
  obtain ⟨U,hp,n,s,hs⟩ := ((vanishing R (J.j '' E)).finite_iff.mp h) p.val
  refine ⟨J.pre U,hp,n,fun k ↦ J.restriction U (s k),fun y hy ↦ ?_⟩
  rw [← map_closed J E y,hs y.val hy,generatedAt,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun t ↦ Ideal.span (Set.range t)) (funext fun i ↦ J.germRestrict_apply y hy (s i))

theorem quotient_generators {X : Type} [TopologicalSpace X] (C : Atlas X)
    (I : DefiningIdeal C.object) (Z : Set I.base) (hz : C.AnalyticSubset (I.j '' Z)) :
    LocallyFinitelyGenerated (vanishing I.object Z).asModule := by
  apply restrict_finite
  rw [atlas_vanishing]
  exact (Atlas.vanishing_coherent hz).1

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
