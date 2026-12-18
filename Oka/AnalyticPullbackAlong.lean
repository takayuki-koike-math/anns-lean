module

public import Oka.AnalyticPullbackSquare
public import Oka.SquareTraceDefinition
public import Oka.TraceTensorAction

/-! Representatives for the base homomorphism written along a fibre, and compatibility without any point transport. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare TraceTensor
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)

omit [T2Space Y] in
theorem along_rep (y : Y) (x : Fiber f y) {s : baseStalk B y} {H : Y → ℂ}
    (hs : Rep B s H) :
    Rep A (alongHom (liftReduced u).σ y x s) (fun z => H (f z)) := by
  obtain ⟨p,e⟩ := x
  change f p = y at e
  subst y
  exact Rep.pull u (x := p) hs

theorem along_compatible (p : space u v a c) {D : Type} [CommRing D]
    (α : baseStalk A p.val.1 →+* D) (β : baseStalk C p.val.2 →+* D)
    (h : ∀ s, α (alongHom (liftReduced u).σ (r (second u v a c p))
      (onFibre (square u v a c b) (second u v a c p) ⟨p,rfl⟩) s) =
        β (onStalk v p.val.2 s)) :
    Compatible u v a c p α β := by
  intro H s t hs ht
  have e := along_rep u (r (second u v a c p))
    (onFibre (square u v a c b) (second u v a c p) ⟨p,rfl⟩) ht
  exact (congrArg α ((hs.pull u).unique e)).trans (h t)
end Oka.Grauert.AnalyticPullback
