module

public import ANNS.ChapterIII.SurfaceBranchExceptional

/-! # ANNS III.2.71–72. The total transform of a coordinate arrangement on a surface -/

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
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
variable [T1Space X] (c : Center M p 1) {z : c.space}

theorem panel_locus (i : Fin 2) (hz : z ∈ c.divisor) (hi : z ∈ (panel c i).source)
    (hp : p ∈ B) {s : Finset (Fin 2)}
    (ha : ∀ᶠ w in 𝓝 p, w ∈ B ↔ ∃ j ∈ s, c.e w j = 0) :
    ∀ᶠ w in 𝓝 z, c.proj w ∈ B ↔ w ∈ c.divisor ∨
      ((i.succAbove 0 ∈ s ∧ panel c i z 0 = 0) ∧ (upstairs c i hi).e w 0 = 0) := by
  have hl := c.regular.continuous.continuousAt (x := z)
  have hb := hl.eventually (show ∀ᶠ w in 𝓝 (c.proj z), _
    by rw [show c.proj z = p from hz]; exact ha)
  filter_upwards [hb,centred c i hz hi,exceptional_axis c i hz hi,slope_zero c i hi]
    with w hw hc he ht
  constructor
  · intro hb'
    by_cases h : w ∈ c.divisor
    · exact Or.inl h
    have hn := mt he.mpr h
    obtain ⟨j,hj,hj'⟩ := hw.mp hb'
    have hne : j ≠ i := fun e => hn (hc.1.symm.trans (e ▸ hj'))
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    rw [Subsingleton.elim k 0] at hj hj'
    have hh := ht.mp ((mul_eq_zero.mp (hc.2.symm.trans hj')).resolve_left hn)
    exact Or.inr ⟨⟨hj,hh.1⟩,hh.2⟩
  rintro (h|⟨⟨hj,h₀⟩,h₁⟩)
  · exact (show c.proj w = p from h).symm ▸ hp
  refine hw.mpr ⟨_,hj,?_⟩
  rw [hc.2,ht.mpr ⟨h₀,h₁⟩,mul_zero]

variable [T2Space X] [SecondCountableTopology X]

theorem simple_above_chart (hw : AnalyticSubset M.object B) (hp : p ∈ B)
    {s : Finset (Fin 2)} (ha : ∀ᶠ w in 𝓝 p, w ∈ B ↔ ∃ j ∈ s, c.e w j = 0)
    (hz : z ∈ c.divisor) : SimpleAt c.atlas.object (c.proj ⁻¹' B) z := by
  obtain ⟨i,hi⟩ := cover c hz
  exact of_axes (example_2_31_i c.manifold) (analytic_preimage hw c.morphism)
    (analytic_preimage (point_over c).analytic c.morphism) (upstairs c i hi)
    (exceptional_axis c i hz hi) (panel_locus c i hz hi hp ha)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
