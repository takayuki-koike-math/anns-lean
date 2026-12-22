module

public import ANNS.ChapterIII.ResolutionTowerPull

/-! # ANNS III.2.71–72. A common finite bound on all open pieces over a fixed compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels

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
variable (t : Tower π W)

/-- The inverse image of a subset of W outside the compact set is empty
if the piece of W seen by the open base is contained in that compact set. -/
theorem avoids (D : Square i ρ π) {K : Set R.space} (h : range i.val.base ∩ W ⊆ K)
    {B : Set G.space} (hb : B ⊆ π.val.base ⁻¹' (W \ K)) :
    D.lift.val.base ⁻¹' B = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have e := hb (show D.lift.val.base y ∈ B from hy)
  rw [mem_preimage,D.point] at e
  exact e.2 (h ⟨⟨_,rfl⟩,e.1⟩)

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem stationary (D : Square i ρ π) {K : Set R.space}
    (h : range i.val.base ∩ W ⊆ K) {n : ℕ} {B : Set (t.level n).space}
    (hb : B ⊆ (t.initial n).val.base ⁻¹' (W \ K))
    (ht : Over (t.tail n) B) (he : Over (t.edge n) B) :
    Over ((pull t D).tail n) ∅ ∧ Over ((pull t D).edge n) ∅ := by
  have e := avoids (level t i n).square h hb
  have a := modification (tail_square t D n) ht
  have b := modification (edge_square t i n) he
  rw [e] at a b
  exact ⟨a,b⟩

theorem steps_of_tail (u : Tower π W) (a : Over (u.tail n) ∅) :
    ∃ m ≤ n, Steps π W m := by
  obtain ⟨m,hm,s⟩ := u.stages n
  have b : Steps (u.tail n ≫ u.initial n) W (m+0) := s.comp (.iso a)
  rw [← u.factor] at b
  exact ⟨m,hm,b⟩

theorem uniform_bound (K : Set R.space) (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ {T S : LocRingSpC} {i : T ⟶ R}
      [LocallyRingedSpace.IsOpenImmersion i.val] {ρ : S ⟶ T} (D : Square i ρ π),
      range i.val.base ∩ W ⊆ K →
      Over ((pull t D).tail n) ∅ ∧ Over ((pull t D).edge n) ∅ ∧
        ∃ m ≤ n, Steps ρ (i.val.base ⁻¹' W) m := by
  filter_upwards [t.finite K hk] with n hn
  obtain ⟨B,hb,ht,he⟩ := hn
  intro T S i hi ρ D h
  obtain ⟨f,g⟩ := stationary t D h hb ht he
  exact ⟨f,g,steps_of_tail _ f⟩

include t in
theorem finite_on (D : Square i ρ π) {K : Set R.space}
    (hk : IsCompact K) (h : range i.val.base ∩ W ⊆ K) :
    ∃ m, Steps ρ (i.val.base ⁻¹' W) m := by
  obtain ⟨_,u⟩ := (uniform_bound t K hk).exists
  obtain ⟨m,_,s⟩ := (u D h).2.2
  exact ⟨m,s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels
