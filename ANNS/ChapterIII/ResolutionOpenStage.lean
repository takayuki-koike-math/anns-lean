module

public import ANNS.ChapterIII.ResolutionOpenChart

/-! # ANNS III.2.71–72. All three forms of a stage restrict to the open base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem square_point (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) {x : R.space} (hp : h.chart.dimension x = n+1)
    {y : T.space} (e : i.val.base y = x) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), Stage ρ {y} ∧
      Nonempty (Square i ρ (PointBlowup.blowdown h hp)) := by
  let := h.hausdorff
  let := h.countable
  let f := h.chart.identification
  let j := i ≫ f.inv
  have := iso_open f.symm
  have hj : LocallyRingedSpace.IsOpenImmersion j.val := comp_open i f.symm.hom
  obtain ⟨S,ρ,s,⟨D⟩⟩ := square_chart j (PointBlowup.origin h hp) (y := y) e
  have k := D.post_iso f
  have eq : j ≫ f.hom = i := by
    rw [show j = i ≫ f.inv from rfl,Category.assoc,f.inv_hom_id,Category.comp_id]
  rw [eq] at k
  exact ⟨S,ρ,s,k⟩

theorem restrict_point {x : R.space} (a : Over π {x})
    (u : ∀ y, i.val.base y = x →
      ∃ (S : LocRingSpC) (ρ : S ⟶ T), Stage ρ {y} ∧ Nonempty (Square i ρ π)) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), (Over ρ ∅ ∨ Stage ρ (i.val.base ⁻¹' {x})) ∧
      Nonempty (Square i ρ π) := by
  by_cases hx : x ∈ range i.val.base
  · obtain ⟨y,hy⟩ := hx
    obtain ⟨S,ρ,t,D⟩ := u y hy
    have e : i.val.base ⁻¹' ({x} : Set R.space) = {y} := by
      ext z
      exact ⟨fun hz => (embedding i).injective ((show i.val.base z = x from hz).trans hy.symm),
        fun hz => (show z = y from hz).symm ▸ hy⟩
    exact ⟨S,ρ,Or.inr (by rwa [e]),D⟩
  have h : range i.val.base ⊆ ({x} : Set R.space)ᶜ := by
    intro y hy he
    exact hx ((show y = x from he) ▸ hy)
  exact ⟨T,𝟙 T,Or.inl (identity_over (space_out i a.target)
    (ReducedFunctions.reduced_open i a.targetReduced)),Separated.avoid_square a h⟩

theorem restrict_stage (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Stage π W) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), (Over ρ ∅ ∨ Stage ρ (i.val.base ⁻¹' W)) ∧
      Nonempty (Square i ρ π) := by
  cases a with
  | point h hp =>
    exact restrict_point (blowdown_over h hp) (fun _ e => square_point i h hp e)
  | chart c =>
    exact restrict_point (point_over c) (fun _ e => square_chart i c e)
  | @universal R G π W m s d =>
    obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i π
    exact ⟨S,ρ,Or.inr (universal_stage D m s d),⟨D⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
