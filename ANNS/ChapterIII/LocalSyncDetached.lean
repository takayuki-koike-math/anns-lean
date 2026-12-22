module

public import ANNS.ChapterIII.LocalBlowCenterSequence
public import ANNS.ChapterIII.SyncFits

/-! # III.2.72. Full open squares through skipped steps -/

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

section
variable [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]

/-- A stage with no center over this open gives a full identity square.
Surjectivity is needed to recover the entire open below. -/
theorem ignored_blow {Z : Set R.space} (b : Stage π Z) (e : i.val.base ⁻¹' Z = ∅) :
    Nonempty (Square i (𝟙 G) π) := by
  obtain ⟨P,q,⟨D⟩⟩ := inverse_image i π
  have hi := Pairs.open_above b.over D e
  have eq : range (𝟙 G : G ⟶ G).val.base = range q.val.base := by
    apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,hx⟩ := b.over.onto (i.val.base y)
      obtain ⟨z,rfl⟩ := D.above ⟨y,hx.symm⟩
      exact ⟨z,(embedding i).injective ((D.point z).symm.trans hx)⟩
    exact fun z _ => ⟨z,rfl⟩
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 G : G ⟶ G).val := iso_open (Iso.refl _)
  obtain ⟨u,t⟩ := compare_open (𝟙 G) q eq
  have := iso_open u
  refine ⟨u.hom ≫ D.lift,comp_open _ _,?_,?_⟩
  · rw [Category.assoc,D.comm,← Category.assoc,t]
  rw [← D.full]
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨u.hom.val.base p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨u.inv.val.base p,congrArg D.lift.val.base (map_comp _ _ u.inv_hom_id p)⟩

theorem ignored_chart (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (e : range i.val.base ⊆ range π.val.base) : Nonempty (Square i (𝟙 G) π) := by
  obtain ⟨v,hv,t⟩ := sub_open i π e
  refine ⟨v,hv,t.trans (Category.id_comp i).symm,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(map_comp v π t x).symm⟩
  rintro ⟨x,hx⟩
  exact ⟨x,(embedding π).injective ((map_comp v π t x).trans hx)⟩

/-- The other history does not move while a detached segment is traversed. -/
theorem skipped_square (p : Detached a r) (e : a.relates i j)
    (h : Retains r (range i.val.base)) : Nonempty (Square i (𝟙 G) π) := by
  induction r generalizing G S with
  | chart π => exact ignored_chart π h
  | blow b =>
    apply ignored_blow b
    exact p e
  | @comp R T N π τ k m r t u v =>
    obtain ⟨D⟩ := u p.1 e h.1
    have l : (a.left π).relates D.lift j := by
      change a.relates (D.lift ≫ π) j
      rw [D.on_id]
      exact e
    obtain ⟨E⟩ := v p.2 l (h.2.mono D.full.le)
    have t := D.compose E
    rw [Category.id_comp] at t
    exact ⟨t⟩

end

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
