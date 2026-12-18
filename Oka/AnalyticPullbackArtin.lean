module

public import Oka.AnalyticPullbackAlong
public import Oka.SquareArtinClosed
public import Oka.ArtinSquareNilpotence

/-! Every compatible pair of local homomorphisms into an Artin local ring extends to the analytic pullback stalk. -/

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
variable (z : Z) (w : Fiber (second u v a c) z)

theorem artin_test :
    ArtinTest (liftReduced u) (vertical u v a c b) (liftReduced v) (square u v a c b) z w := by
  obtain ⟨p,e⟩ := w
  change second u v a c p = z at e
  subst z
  intro D _ _ _ α β _ h t
  let _ : IsLocalRing (baseStalk C p.val.2) := StalkRing.isLocal (unthick C) c p.val.2
  have l : Compatible u v a c p α β := along_compatible u v a c b p α β t
  let β₀ : baseStalk C p.val.2 →+* D := β
  obtain ⟨n,hn⟩ := ArtinSquare.kills_power β₀ h
  have k : ProductGerm.maximalAt C p.val.2 ^ n ≤ RingHom.ker β₀ := by
    rw [ProductGerm.maximalAt,maximal_eq (unthick C) c p.val.2]
    exact hn
  obtain ⟨θ,hθ,_⟩ := extend u v a c b p α β l k
  exact ⟨θ,hθ⟩
end Oka.Grauert.AnalyticPullback
