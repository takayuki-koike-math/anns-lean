import ANNS.ChapterIII.SurfaceAdjunction

noncomputable section
open Set ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry Intersection CurveIndex Adjunction HolBundle HolBundle.Line Atlas
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (a : A.Pure 2)
    (r : Resolver A.object) (P : Weil.Component A.object)
    (hp : IsCompact P.val) (hr : P.val ⊆ Reduction.regularPart A.object P.val)

example :
    pair A.manifold (A.pure_iff.mpr a) r (unitCycle P hp) (Principal.single P) =
      algebraicDegree (branch a r P hp).pure (HolBundle.Line.cl (normalLine a r P hp hr)) :=
  example_2_145 a r P hp hr

include hr in
example :
    2 * (genus (branch a r P hp).atlas : ℤ) - 2 =
      (branch a r P hp).degree (HolBundle.Line.cl (Tangent.canonical a)) +
        pair A.manifold (A.pure_iff.mpr a) r (unitCycle P hp) (Principal.single P) :=
  genus_formula a r P hp hr

example {Z : Set X} (j : IsSubmanifold A Z) (b : j.atlas.Pure 1) :
    HolBundle.Isomorphic (Tangent.canonical b)
      (HolBundle.Line.tensor (backLine (curve_regular a j b) (Tangent.canonical a))
        (normalBundle a j b)) :=
  exercise_3_i_closed a j b
