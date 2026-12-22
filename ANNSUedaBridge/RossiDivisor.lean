module

public import ANNSUedaBridge.RossiWindow

/-! # ANNS IV.6.15. On two central windows the residual is a power of a local equation times a section -/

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
open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {Ω : Set X} {A : Cover C J Ω} {n : ℕ}
namespace PatchExtension
variable (S : D.Selection A) (h : IsClosed C) (w : W ≤ D.whole)

variable (e : SurfaceMatch L) (u : D.cycles) (b : S.Vertices)

variable (c : S.Factors)

def divides : Prop := ∀ a d (x : X) (ha : x ∈ S.window a) (hd : x ∈ S.window d),
    ev x ha (b a) - D.atPoint (S.idx a) (S.idx d) x (S.le a ha) (S.le d hd) u.val -
       ev x hd (b d) =
      A.coord (S.chart a) x ^ (n+1) * ev (U := S.window a ⊓ S.window d) x ⟨ha,hd⟩ (c a d)

theorem window_multiple (hc : divides (n:=n) S u b c) (i j : S.val) :
    Multiple (R:=surface L W) (U:=zone (X:=X) S h w i j) (Subtype.val ⁻¹' C) (n+1)
      (errorTerm S h w e u b ![.inl i,.inl j]) := by
  let r : ∀ y : W, y ∈ zone S h w i j → y.val ∈ S.window i ⊓ S.window j :=
    fun _ k => ⟨k 0,k 1⟩
  refine ⟨equationOn S h w e i j,-onOpen e r (c i j),?_,?_⟩
  · intro p hp
    exact (equationOn_pt S h w e i j p).trans
      ((A.zero_iff _ _ (S.subset i (p.property 0))).mpr hp)
  apply pt_ext (L:=L) (V:=zone (X:=X) S h w i j)
  intro p
  rw [err_pt,map_mul,map_pow,map_neg,equationOn_pt,pt_onOpen,
    hc i j _ (p.property 0) (p.property 1),mul_neg]

end PatchExtension
end RossiTest
end
end ANNS.ChapterIV.JetTopology
