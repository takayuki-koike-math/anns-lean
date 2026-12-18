module

public import Oka.AnalyticPullbackCone
public import Oka.AnalyticPairUniversal

/-! Uniqueness and necessary compatibility for a lift to the full analytic fibre product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian AnalyticChart
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable {W : Type} [TopologicalSpace W] {D : Functions W}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of W)} {T : Thickening S D}
variable {i : TopCat.of W ⟶ TopCat.of X} {j : TopCat.of W ⟶ TopCat.of Z}
variable {l : Grauert.Map D A i} {k : Grauert.Map D C j}
variable (m : Layers.Lift T (unthick A) l) (n : Layers.Lift T (unthick C) k)
variable (d : Atlas D) (e : ∀ w : W, f (i w) = r (j w))
variable {δ : ℂ →+* Coeff S ⊤}

local notation "L" => Layers.Lift T (thick u v a c b) (pairing u v a c d l k e)

def Projects (w : L) : Prop :=
  ∀ t : W, (∀ p, pullAt w t (fromFirst u v a c b (arrow u v a c e t) p) = pullAt m t p) ∧
    ∀ q, pullAt w t (fromSecond u v a c b (arrow u v a c e t) q) = pullAt n t q

theorem Projects.extendsPair {w : L} (h : Projects u v a c b m n d e w) (t : W) :
    AnalyticPair.Extends a c m n t ((pullAt w t).comp (quotient u v a c b (arrow u v a c e t))) := by
  constructor
  · exact fun p => (congrArg (pullAt w t)
      (fromFirst_eq u v a c b (arrow u v a c e t) p).symm).trans ((h t).1 p)
  exact fun q => (congrArg (pullAt w t)
    (fromSecond_eq u v a c b (arrow u v a c e t) q).symm).trans ((h t).2 q)

theorem Projects.cone {w : L} (h : Projects u v a c b m n d e w) :
    Cone u v a c m n e := by
  intro t
  have l := h.extendsPair u v a c b m n d e t
  apply (compatible_ker u v a c (arrow u v a c e t) _ l.1 l.2).mp
  intro p hp
  have k : quotient u v a c b (arrow u v a c e t) p = 0 :=
    (quotient_kernel u v a c b _).ge hp
  exact (congrArg (pullAt w t) k).trans (map_zero _)

theorem project_ext {w z : L} (h : Projects u v a c b m n d e w)
    (k' : Projects u v a c b m n d e z) : w = z := by
  apply lift_ext
  intro t
  have ht := AnalyticPair.unique a c m n d (h.extendsPair u v a c b m n d e t)
    (k'.extendsPair u v a c b m n d e t)
  apply RingHom.ext
  intro r
  obtain ⟨s,hs⟩ := quotient_surjective u v a c b (arrow u v a c e t) r
  exact (congrArg (pullAt w t) hs.symm).trans
    ((DFunLike.congr_fun ht s).trans (congrArg (pullAt z t) hs))

theorem Projects.preserves {w : L} (h : Projects u v a c b m n d e w)
    (p : Preserves m δ a.scalars) : Preserves w δ (constants u v a c) := by
  intro t s
  have l := top_preserves u v a c b (arrow u v a c e t) s
  exact (congrArg (pullAt w t) l.symm).trans (((h t).1 _).trans (p t s))
end Oka.Grauert.AnalyticPullback
