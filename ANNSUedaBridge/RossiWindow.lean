module

public import ANNSUedaBridge.RossiCover
public import ANNSUedaBridge.RossiGerm

/-! # ANNS IV.6.15. The sign of the correction and its local defining equation -/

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

abbrev trial : OrderedCech.Comparison.A (O (surface L W)) (expand S h w).B 0 :=
  liftZero (R:=surface L W) (B:=(expand S h w).B) (tentative S h w e b)

abbrev errorTerm (t : Fin 2 → Ind S) : Sec L ((expand S h w).part t) :=
  ((expand S h w).edges e u -
    d (O (surface L W)) (expand S h w).B 0 (trial (X:=X) S h w e b)) t

abbrev zone (i j : S.val) := (expand S h w).part ![.inl i,.inl j]

theorem err_pt (i j : S.val) (p : zone S h w i j) :
    pt L p (errorTerm S h w e u b ![.inl i,.inl j]) =
      -(ev (U:=S.window i) p.val.val (p.property 0) (b i) -
        D.atPoint (S.idx i) (S.idx j) p.val.val (S.le i (p.property 0))
          (S.le j (p.property 1)) u.val -
        ev (U:=S.window j) p.val.val (p.property 1) (b j)) := by
  let t : Fin 2 → Ind S := ![.inl i,.inl j]
  change (surface L W).value (U:=zone (X:=X) S h w i j) p
    ((expand S h w).edges e u t -
     d (O (surface L W)) (expand S h w).B 0 (trial (X:=X) S h w e b) t) = _
  rw [map_sub,Patches.edges_pt,delta_pt,trial,vertex_lift,vertex_lift]
  have hi := tentative_pt S h w e b i ⟨p.val,p.property 0⟩
  have hj := tentative_pt S h w e b j ⟨p.val,p.property 1⟩
  apply Eq.trans (congrArg (_ - ·) (congrArg₂ (· - ·) hj hi))
  change D.atPoint (S.idx i) (S.idx j) _ _ _ u.val - _ = _
  abel

def equationOn (i j : S.val) : Sec L (zone S h w i j) :=
  onOpen (U:=S.window i) e (fun _ k => k 0)
    (ofFunction _ (A.coord (S.chart i)) ((A.holomorphic _).mono (S.subset i)))

theorem equationOn_pt (i j : S.val) (p : zone S h w i j) :
    pt L p (equationOn S h w e i j) = A.coord (S.chart i) p.val.val := by
  unfold equationOn
  rw [pt_onOpen]
  rfl

end PatchExtension
end RossiTest
end
end ANNS.ChapterIV.JetTopology
