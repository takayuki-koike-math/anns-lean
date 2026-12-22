module

public import ANNS.ChapterIII.SurfaceNormalPoint

/-! # ANNS III.2.71–72. Separating a finite collection of point germs and ordinary crossings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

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
open ANNS.ChapterIII.Coherence IdentityGluing
variable {K : Set R.space}

theorem modeled_over (b : Over π E) (h : IsComplexManifold R)
    (g : IsComplexManifold T) (a : ModeledAt R (π.val.base y) n) : ModeledAt T y n := by
  rw [← g.chart.dimension_iff,dimension b h g,h.chart.dimension_iff]
  exact a

theorem separate (h : IsComplexManifold R) (hw : AnalyticSubset R W)
    (hd : Dense Wᶜ) (hf : (remaining R W).Finite)
    (ha : ∀ z ∈ remaining R W, ModeledAt R z 2 ∧ PreparedAt R W z) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), n ≤ (remaining R W).ncard ∧
      IsComplexManifold T ∧ Steps π W n ∧
      ∀ z ∈ π.val.base ⁻¹' W, SimpleAt T (π.val.base ⁻¹' W) z := by
  generalize hk : (remaining R W).ncard = k
  induction k using Nat.strong_induction_on generalizing R with
  | ind k ih =>
    rcases (remaining R W).eq_empty_or_nonempty with he|⟨x,hx⟩
    · refine ⟨R,𝟙 R,0,Nat.zero_le _,h,Steps.identity (example_2_31_i h)
        (Components.manifold_reduced h) _,?_⟩
      intro z hz
      change SimpleAt R W z
      by_contra h'
      exact (show z ∉ remaining R W by simp [he]) ⟨hz,h'⟩
    obtain ⟨d,a⟩ := ha _ hx
    have hp : h.chart.dimension x = 1+1 := h.chart.dimension_iff.mpr d
    let π := blowdown h hp
    have g := (PointBlowup.manifold h hp).1
    have b := blowdown_over h hp
    have e := remaining_step h hp hw hx.1 a
    have hs : Disjoint ({x} : Set R.space) (remaining R W \ {x}) :=
      disjoint_left.mpr (fun _ h h' => h'.2 h)
    have hb := away_bij b hs
    have hf' := hf.sdiff.preimage hb.injOn
    have hl : (remaining (blowup h hp) (π.val.base ⁻¹' W)).ncard < k := by
      rw [← hk]
      exact lt_of_le_of_lt ((ncard_le_ncard e hf').trans hb.ncard_eq.le)
        (ncard_lt_ncard ⟨sdiff_subset,fun hh => (hh hx).2 (mem_singleton x)⟩ hf)
    have ha' (z) (hz : z ∈ remaining (blowup h hp) (π.val.base ⁻¹' W)) :
        ModeledAt (blowup h hp) z 2 ∧ PreparedAt (blowup h hp) (π.val.base ⁻¹' W) z :=
      ⟨modeled_over (y := z) b h g (ha _ (e hz).1).1,
        prepared_away (y := z) b (e hz).2 (ha _ (e hz).1).2⟩
    obtain ⟨S,ρ,n,hn,hs,t,l⟩ := ih _ hl g (analytic_preimage hw π)
      (b.dense_preimage hd) (hf'.subset e) ha' rfl
    exact ⟨S,ρ ≫ π,1+n,by omega,hs,(Steps.point h hp hx.1).comp t,l⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
