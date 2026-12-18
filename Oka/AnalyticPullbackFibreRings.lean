module

public import Oka.AnalyticPullbackSquare
public import Oka.SquareFibreTensor

/-! Identification of the base change comparison on fibre rings with the actual isomorphism on closed fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)

omit [T2Space Y] in
theorem old_at (p : space u v a c) :
    IdealFamily.pulled (liftReduced u)
      (TraceFormal.pointIdeal (unthick B) (r (second u v a c p))) (first u v a c p) =
      oldIdeal u v a c p := by
  rw [← square_points u v a c p,IdealFamily.pulled,TraceFormal.pointIdeal,
    IdealFamily.along_point]
  rfl

theorem new_at (p : space u v a c) :
    IdealFamily.pulled (vertical u v a c b)
      (TraceFormal.pointIdeal (unthick C) (second u v a c p)) p =
      newIdeal u v a c b p := by
  change (TraceFormal.pointIdeal (unthick C) (second u v a c p)
    (second u v a c p)).map (pullAt (vertical u v a c b) p) = _
  rw [TraceFormal.pointIdeal,IdealFamily.along_point]
  rfl

theorem fibre_quotients (p : space u v a c)
    {I : Ideal (baseStalk A p.val.1)} {J : Ideal (ringAt u v a c p)}
    (hi : I = oldIdeal u v a c p) (hj : J = newIdeal u v a c b p)
    (l : I ≤ J.comap (fromFirst u v a c b p)) :
    Function.Bijective (Ideal.quotientMap J (fromFirst u v a c b p) l) := by
  subst I
  subst J
  exact closed_bijective u v a c b p

theorem fibre_rings (z : Z) (w : Fiber (second u v a c) z) :
    Function.Bijective (fibreRings (liftReduced u) (vertical u v a c b)
      (liftReduced v) (square u v a c b) z w) := by
  obtain ⟨p,e⟩ := w
  change second u v a c p = z at e
  subst z
  exact fibre_quotients u v a c b p (old_at u v a c p) (new_at u v a c b p)
    (fun _ h => maps_pulled (liftReduced u) (vertical u v a c b)
      (square u v a c b) (maps_point (liftReduced v) (second u v a c p)) p _ h)
end Oka.Grauert.AnalyticPullback
