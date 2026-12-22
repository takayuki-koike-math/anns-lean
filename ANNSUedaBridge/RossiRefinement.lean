module

public import ANNSUedaBridge.RossiValues
public import ANNSUedaBridge.RossiCoboundary
public import ANNSUedaBridge.PanelComparison

/-! # ANNS IV.6.15. Restricting ambient analytic cocycles to the selected sublevel -/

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

/-- The open subspace can be chosen before the covering S, an important point in (308). -/
structure Patches (D : Panels C) (W : Opens X) (I : Type) where
  B : I → Opens W
  total : iSup B = ⊤
  idx : I → Fin D.size
  le : ∀ i (x : W), x ∈ B i → x.val ∈ D.patch (idx i)

namespace Patches
variable (S : Patches D W I)
abbrev part {n : ℕ} (t : Fin (n+1) → I) : Opens W := meet (X:=TopCat.of W) S.B t

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
variable (e : SurfaceMatch L) (u : D.cycles)

def edges : A (O (surface L W)) S.B 1 := fun t =>
  onOpen (V:=S.part t) (U:=D.patch (S.idx (t 0)) ⊓ D.patch (S.idx (t 1))) e
    (fun x hx => ⟨S.le _ x (hx 0),S.le _ x (hx 1)⟩) (u.val (S.idx (t 0)) (S.idx (t 1)))

theorem edges_pt (t : Fin 2 → I) (p : S.part t) :
    (surface L W).value (U:=S.part t) p (S.edges e u t) =
      D.atPoint (S.idx (t 0)) (S.idx (t 1)) p.val.val
        (S.le _ p.val (p.property 0)) (S.le _ p.val (p.property 1)) u.val :=
  pt_onOpen (V:=S.part t) (U:=D.patch (S.idx (t 0)) ⊓ D.patch (S.idx (t 1))) e
    (fun x hx => ⟨S.le _ x (hx 0),S.le _ x (hx 1)⟩) (u.val (S.idx (t 0)) (S.idx (t 1))) p

theorem cocycle : d (O (surface L W)) S.B 1 (S.edges e u) = 0 := by
  funext t
  apply pt_ext (V:=S.part t) (L:=L)
  intro p
  change (surface L W).value p (d _ _ 1 (S.edges e u) t) = pt L p 0
  rw [map_zero,next_pt]
  rw [edges_pt,edges_pt,edges_pt]
  have E := u.property (S.idx (t 0)) (S.idx (t 1)) (S.idx (t 2)) p.val.val
    (S.le _ _ (p.property 0)) (S.le _ _ (p.property 1)) (S.le _ _ (p.property 2))
  rw [sub_add_eq_add_sub,add_comm,sub_eq_zero]
  exact E

end Patches
end RossiTest
end
end ANNS.ChapterIV.JetTopology
