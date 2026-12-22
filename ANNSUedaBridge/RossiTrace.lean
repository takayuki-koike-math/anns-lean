module

public import ANNSUedaBridge.RossiRefinement
public import ANNSUedaBridge.GermArithmetic

/-! # ANNS IV.6.15. Restriction of an actual Čech primitive to the closed germ -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
namespace Patches
variable (S : Patches D W I)

def trace (i : I) : Opens C :=
  ⟨Subtype.val ⁻¹' spread (S.B i),(spread (S.B i)).isOpen.preimage continuous_subtypeVal⟩

theorem trace_total (h : C ⊆ W) : iSup S.trace = ⊤ := by
  refine top_unique (fun x _ => ?_)
  let y : W := ⟨x.val,h x.property⟩
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show y ∈ iSup S.B by rw [S.total]; trivial)
  exact le_iSup S.trace i (show x ∈ S.trace i from ⟨y,hi,rfl⟩)

theorem within (i : I) : spread (S.B i) ≤ D.patch (S.idx i) := by
  rintro _ ⟨x,h,rfl⟩
  exact S.le i x h

def refinement : Refinement (X:=TopCat.of C) D.trace S.trace :=
  ⟨S.idx,fun i _ h => S.within i h⟩

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
variable (e : SurfaceMatch L) (u : D.cycles)

def primitive (b : A (O (surface L W)) S.B 0) (i : I) : space (spread (S.B i)) :=
  ambient e (V:=S.B i) (vertex b i)

theorem difference (b : A (O (surface L W)) S.B 0)
    (hb : d (O (surface L W)) S.B 0 b = S.edges e u)
    (i j : I) (z : X) (hi : z ∈ spread (S.B i)) (hj : z ∈ spread (S.B j)) :
    D.atPoint (S.idx i) (S.idx j) z (S.within i hi) (S.within j hj) u.val +
      ev z hi (S.primitive e b i) = ev z hj (S.primitive e b j) := by
  let y : W := ⟨z,spread_le hi⟩
  have yi : y ∈ S.B i := (spread_iff y).mp hi
  have yj : y ∈ S.B j := (spread_iff y).mp hj
  have hy : y ∈ S.part ![i,j] := by
    intro a
    fin_cases a
    · exact yi
    · exact yj
  have k := delta_pt b ![i,j] ⟨y,hy⟩
  rw [hb,S.edges_pt] at k
  have ei := ambient_pt e (V:=S.B i) (vertex b i) ⟨y,yi⟩
  have ej := ambient_pt e (V:=S.B j) (vertex b j) ⟨y,yj⟩
  exact eq_sub_iff_add_eq.mp (k.trans (congrArg₂ (· - ·) ej.symm ei.symm))

end Patches
end RossiTest
end
end ANNS.ChapterIV.JetTopology
