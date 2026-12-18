module

public import ANNS.ChapterIII.NilpotentSections

/-! # ANNS III.2.52. A uniform bound on nearby nilradical stalks -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

theorem bound (h : IsComplexSpace R) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ n : ℕ, ∀ y ∈ U, (nil R).atPoint y ^ n = ⊥ := by
  obtain ⟨U,hx,m,s,hs⟩ := (nil R).finite_iff.mp (nil_coherent h).1 x
  have hn (a : Fin m) : IsNilpotent (germAt R hx (s a)) :=
    (mem_nil _).mp ((hs x hx).ge (Ideal.subset_span (Set.mem_range_self a)))
  obtain ⟨V,i,hv,h'⟩ := shrink hx s hn
  let t (a : Fin m) := R.space.presheaf.map (homOfLE i).op (s a)
  obtain ⟨n,e⟩ := span_nil t h'
  refine ⟨V,hv,n,fun y hy ↦ ?_⟩
  have he : Ideal.map (germAt R hy) (Ideal.span (Set.range t)) = (nil R).atPoint y := by
    rw [hs y (i hy),generatedAt,Ideal.map_span,← Set.range_comp]
    exact congrArg (fun f ↦ Ideal.span (Set.range f)) (funext fun a ↦ germAt_res i hy (s a))
  rw [← he,← Ideal.map_pow,e]
  exact Ideal.map_bot

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
