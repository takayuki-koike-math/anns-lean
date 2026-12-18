module

public import Oka.AnalyticPullbackUniversalExt

/-! The fibre product of reduced analytic spaces represents compatible pairs on locally presented nonreduced test spaces. -/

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

theorem of_product
    (w : AnalyticPair.Target (T := T) (l := l) (r := k) a c d)
    (h : AnalyticPair.Projects a c m n d w) (q : Cone u v a c m n e) :
    ∃ z : L, Projects u v a c b m n d e z := by
  have eq : ∀ t : W, ideal u v a c (pairArrow i j t) ≤ RingHom.ker (pullAt w t) :=
    fun t => (compatible_ker u v a c (arrow u v a c e t) (pullAt w t)
      (h t).1 (h t).2).mpr (q t)
  let l' := AnalyticEqualizer.local_equations (alongLeft u a c) (alongRight v a c)
    (Cartesian.atlas a c) b
  let z : L := ClosedQuotient.descend (unthick (product a c)) (ideal u v a c) w
    (Cartesian.atlas a c) l' (lands u v a c e) eq
  have hz (t : W) (s) : pullAt z t (quotient u v a c b (arrow u v a c e t) s) =
      pullAt w t s :=
    ClosedQuotient.descend_germ (unthick (product a c)) (ideal u v a c) w
      (Cartesian.atlas a c) l' (lands u v a c e) eq t s
  refine ⟨z,fun t => ⟨fun p => ?_,fun r => ?_⟩⟩
  · exact (congrArg (pullAt z t) (fromFirst_eq u v a c b _ p)).trans
      ((hz t _).trans ((h t).1 p))
  exact (congrArg (pullAt z t) (fromSecond_eq u v a c b _ r)).trans
    ((hz t _).trans ((h t).2 r))

variable (s : Presented T δ) (p : Preserves m δ a.scalars)

include s p in
theorem universal :
    (∃! w : L, Projects u v a c b m n d e w) ↔ SectionCone u v m n e := by
  rw [← cone_iff u v a c m n e]
  constructor
  · rintro ⟨w,h,_⟩
    exact h.cone u v a c b m n d e
  intro q
  obtain ⟨w,h,_⟩ := AnalyticPair.universal a c m n d s p (q.preserves u v a c b m n e p)
  obtain ⟨z,hz⟩ := of_product u v a c b m n d e w h q
  exact ⟨z,hz,fun y hy => project_ext u v a c b m n d e hy hz⟩

variable (q : SectionCone u v m n e)

def lift : L :=
  ((universal u v a c b m n d e s p).mpr q).exists.choose

theorem lift_projects : Projects u v a c b m n d e (lift u v a c b m n d e s p q) :=
  ((universal u v a c b m n d e s p).mpr q).exists.choose_spec

theorem lift_preserves :
    Preserves (lift u v a c b m n d e s p q) δ (constants u v a c) :=
  (lift_projects u v a c b m n d e s p q).preserves u v a c b m n d e p
end Oka.Grauert.AnalyticPullback
