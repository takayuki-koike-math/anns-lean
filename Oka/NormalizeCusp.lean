module

public import Oka.NormalizeCuspMap
public import Oka.NormalizeEmbeddedNormal
public import Oka.NormalizeExplicitInverse

/-! Recognition of t ↦ (t²,t³) as an actual normalization. Its inverse is holomorphic exactly away from the cusp. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap


namespace Cuspidal

local instance targetLC : LocallyCompactSpace Cusp.curve :=
  (Stein.locallyClosed analytic).locallyCompactSpace

theorem regular (x : Cusp.curve) : x ∈ reg target ↔ x ≠ origin := by
  rw [subspace_reg analytic,Cusp.smooth_eq,part_iff]

theorem inverse (x : Cusp.curve) (h : x ∈ reg target) : HasInverseAt morphism x := by
  refine ⟨Cusp.homeo.symm,ratio_point _,Eventually.of_forall ?_,?_⟩
  · intro z y hy
    subst z
    exact Cusp.homeo.symm_apply_apply y
  intro r hr
  obtain ⟨g,hg,e⟩ := (subspace_hol Cusp.finite.space _ r).mp hr
  have t := Cusp.ratio_analytic ((part_iff x).mpr ((regular x).mp h))
  refine (subspace_hol analytic x _).mpr ⟨g ∘ Cusp.ratio,hg.comp_of_eq t rfl,?_⟩
  exact (Cusp.homeo.symm.continuous.tendsto x).eventually e

theorem recognized : IsNormalization morphism := by
  have a : Atlas target := subspace_atlas analytic
  exact normalization_of_inverse a (subspace_atlas Cusp.finite.space) morphism
    (open_normal_subspace (Z := Cusp.line) isOpen_univ) proper bijective.2 finite
    ((dense_reg a).preimage Cusp.homeo.isOpenMap) inverse

theorem not_normal : ¬ NormalAt target origin := by
  exact fun n => Cusp.not_surjective ((subspace_normal analytic origin).mp n)

theorem normal_iff (x : Cusp.curve) : NormalAt target x ↔ x ≠ origin := by
  refine ⟨fun n e => ?_,fun e => regular_normal ((regular x).mpr e)⟩
  subst x
  exact not_normal n

theorem exceptional_eq : exceptional target = {origin} := by
  ext x
  change (¬ NormalAt target x) ↔ x = origin
  rw [normal_iff,not_not]

theorem not_integrally_closed : ¬ IsIntegrallyClosed (baseStalk target origin) :=
  fun e => not_normal ((normalAt_iff_integrallyClosed recognized.target).mpr e)

end Cuspidal
end Oka.Grauert.Normalize
