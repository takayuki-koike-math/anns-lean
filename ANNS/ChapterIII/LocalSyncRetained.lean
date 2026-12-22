module

public import ANNS.ChapterIII.LocalSyncSquares

/-! # III.2.72. Intrinsic finite factorizations on retained opens -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened

open Marked Marked.Synchronization
attribute [local instance] Square.immersion
variable {R S T L G N Q P B : LocRingSpC} {n m k l : ℕ}
  {π : T ⟶ R} {ρ : L ⟶ S} {i : G ⟶ R} {j : G ⟶ S}
  {r : Route π k} {s : Route ρ l} {a : Pairs R S}

open StrictBlowup.RegularCenter

/-- The chart steps disappear, but each blowup may still be counted,
even when its restriction is an isomorphism. -/
theorem retained_steps [LocallyRingedSpace.IsOpenImmersion i.val]
    {W : Set R.space} (h : IsComplexManifold R) (t : Within r W)
    (e : Retains r (range i.val.base)) :
    ∃ (P : LocRingSpC) (q : P ⟶ G), Nonempty (Square i q π) ∧
      Steps q (i.val.base ⁻¹' W) k := by
  induction r generalizing G with
  | chart π =>
    have g := OpenRestriction.manifold i h
    exact ⟨G,𝟙 _,ignored_chart π e,
      Steps.identity (example_2_31_i g) (Components.manifold_reduced g) _⟩
  | @blow R T π Z b =>
    obtain ⟨P,q,⟨D⟩⟩ := inverse_image i π
    exact ⟨P,q,⟨D⟩,.single (stage_pull D b) (preimage_mono t)⟩
  | @comp R T N π τ k m r u ih it =>
    obtain ⟨P,q,⟨D⟩,c⟩ := ih h t.1 e.1
    obtain ⟨M,z,⟨E⟩,s⟩ := it (r.manifold h) t.2 (e.2.mono D.full.le)
    rw [← D.compare_set] at s
    exact ⟨M,z ≫ q,⟨D.compose E⟩,c.comp s⟩

/-- Compare two charts obtained by restricting the targets of different
runs, using the full squares on the smaller of the two opens. -/
theorem included_on {W : Set R.space} {C D : LocalBlowups.Chart W}
    {π : T ⟶ R} {ρ : L ⟶ R}
    (c : Square C.incl C.proj π) (d : Square D.incl D.proj ρ)
    (e : C.region ≤ D.region)
    {P : LocRingSpC} {q : P ⟶ C.base}
    (u : Square C.incl q π) (v : Square C.incl q ρ) : C.Included D := by
  obtain ⟨z,_,t⟩ := compare_square c u
  have := iso_open z
  have sub : range v.lift.val.base ⊆ range d.lift.val.base := by
    rw [v.full,d.full]
    exact preimage_mono e
  obtain ⟨l,hl,w⟩ := sub_open v.lift d.lift sub
  refine ⟨z.hom ≫ l,comp_open _ _,?_,?_⟩
  · rw [Chart.map,← d.comm,← Category.assoc,Category.assoc z.hom,w,Category.assoc,
      v.comm,← Category.assoc,t]
    rfl
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change D.map.val.base (l.val.base (z.hom.val.base y)) ∈ C.region
    have eq : l ≫ D.map = q ≫ C.incl := by
      rw [Chart.map,← d.comm,← Category.assoc,w,v.comm]
    rw [map_comp _ _ eq]
    exact ⟨_,rfl⟩
  intro hx
  have mem : ρ.val.base (d.lift.val.base x) ∈ C.region := by
    rw [d.point]
    exact hx
  obtain ⟨y,hy⟩ := v.above mem
  have h₀ : l.val.base y = x := (embedding d.lift).injective ((map_comp _ _ w y).trans hy)
  exact ⟨z.inv.val.base y,(congrArg l.val.base (map_comp _ _ z.inv_hom_id y)).trans h₀⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
