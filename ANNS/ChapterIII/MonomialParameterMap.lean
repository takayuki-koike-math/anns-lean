module

public import ANNS.ChapterIII.MonomialParameterManifold

/-! # ANNS III.2.71–72. A parametrization simultaneously straightening all subfamilies of local parameters. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}
open SurfaceDescent SurfaceDescent.Curve
variable {t : Fin (n+1) → LocalRing M.object p}

theorem local_chart (h : IsComplexManifold R)
    (d : ModeledAt R x (n+1)) (s : Fin (n+1) → LocalRing R x)
    (e : maximalIdeal (LocalRing R x) = Ideal.span (range s)) :
    ∃ (Ω : Opens (H (n+1))) (j : model Ω ⟶ R) (o : Ω),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ o.val = 0 ∧ j.val.base o = x ∧
      ∀ (W : Set R.space) {k : ℕ} (l : Fin k → Fin (n+1)), AnalyticSubset R W →
        (vanishing R W).atPoint x = Ideal.span (range (s ∘ l)) →
        ∀ᶠ q : Ω in 𝓝 o, j.val.base q ∈ W ↔ ∀ i, q.val (l i) = 0 := by
  obtain ⟨c,u⟩ := manifold_coordinates h d s e
  let Ω := target (show Chart R.space from ⟨n+1,c.e⟩)
  let j : model Ω ⟶ R := morphism (param_regular c.admitted) ≫ h.chart.identification.hom
  have hj : LocallyRingedSpace.IsOpenImmersion j.val := by
    let _ := param_open c.admitted
    let _ := iso_open h.chart.identification
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      ((morphism (param_regular c.admitted)).val ≫ h.chart.identification.hom.val))
  let o : Ω := ⟨_,c.e.map_source c.mem⟩
  have ho : j.val.base o = x := c.e.left_inv c.mem
  refine ⟨Ω,j,o,hj,c.zero,ho,fun W k l a w => ?_⟩
  have t : Tendsto j.val.base (𝓝 o) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (j.val.base o) from congrArg nhds ho.symm]
    exact j.val.base.hom.continuous.continuousAt
  filter_upwards [t.eventually (u W l a w)] with q hq
  change c.e.symm q.val ∈ W ↔ ∀ i, c.e (c.e.symm q.val) (l i) = 0 at hq
  rw [c.e.right_inv q.property] at hq
  exact hq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters
