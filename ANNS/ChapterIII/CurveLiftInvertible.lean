module

public import ANNS.ChapterIII.CurveLiftFinite

/-! # ANNS III.2.71–72. Lifting a dominating smooth curve across every point blow-up over the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

theorem principal_germ (h : IsComplexManifold N) (hd : ∀ p, localDim N p ≤ 1)
    (I : DefiningIdeal N) (p : N.space) : (I.atPoint p).IsPrincipal := by
  let _ := (example_2_31_i h).noetherian p
  have hn := CurveNormalization.smooth_normal (R := N) (x := p) (h.chart p)
  let _ := hn.1
  let _ := hn.2
  let _ := Curve.dedekind (LocalRing N p) (hd p)
  infer_instance

theorem lifts (a : Over f A) (h : IsComplexManifold N) (hd : ∀ p, localDim N p ≤ 1)
    (k : IsComplexSpace T) (e : u ≫ π = f) (hy : π.val.base y ∈ A)
    (d : BlowsUp (vanishing T {y}) q) : ∃! v : N ⟶ S, v ≫ q = u := by
  subst f
  apply d.universal u a.source
  apply invertible_of_principal_stalks h
    (extend_finite u (theorem_2_163 k (point_smooth k y).1).1) _ (principal_germ h hd _)
  rw [extend_support,support_vanishing (point_smooth k y).1]
  apply a.dense.mono
  intro p hp he
  apply hp
  change π.val.base (u.val.base p) ∈ A
  rwa [show u.val.base p = y from he]

theorem increase (a : Over f A) (hf : FiniteMap f) (h : IsComplexManifold N)
    (hd : ∀ p, localDim N p ≤ 1) (c : Over π A) (e : u ≫ π = f)
    (hy : π.val.base y ∈ A) (ht : y ∈ singular T)
    (b : Over q {y}) (d : BlowsUp (vanishing T {y}) q) :
    ∃ (v : N ⟶ S) (_ev : v ≫ q = u) (e' : v ≫ q ≫ π = f),
      (∀ x, level x e ≤ level x e') ∧ level (π.val.base y) e < level (π.val.base y) e' := by
  obtain ⟨v,ev,_⟩ := lifts a h hd c.source e hy d
  have e' : v ≫ q ≫ π = f := by rw [← Category.assoc,ev,e]
  have c' := b.comp c a.analytic a.downstairs (Subset.refl _) (singleton_subset_iff.mpr hy)
  obtain ⟨hv,hs⟩ := finite_lift c' hf a.onto e'
  have hq := finite_factor b (finite_lift c hf a.onto e).1 hs ev
  exact ⟨v,ev,e',fun x => level_le x e ev e',level_lt e ev e' b d hq hv hs rfl ht⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
