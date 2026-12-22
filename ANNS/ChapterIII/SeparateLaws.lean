module

public import ANNS.ChapterIII.SeparateSide

/-! # ANNS III.2.71–72. Closed centers, density and change of base between the two parts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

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

structure PairBase (R : LocRingSpC) (W Z : Set R.space) : Prop where
  space : IsComplexSpace R
  reduced : Reduced R
  left : AnalyticSubset R W
  right : AnalyticSubset R Z
  dense : Dense (W ∪ Z)ᶜ
  outside : SmoothOff R (W ∪ Z)

theorem PairBase.swap (h : PairBase R W Z) : PairBase R Z W :=
  ⟨h.space,h.reduced,h.right,h.left,by rw [union_comm]; exact h.dense,
    by rw [union_comm]; exact h.outside⟩

theorem PairBase.dense_left (h : PairBase R W Z) : Dense Wᶜ :=
  h.dense.mono (compl_subset_compl.mpr subset_union_left)

theorem PairBase.pull (h : PairBase R W Z) (a : Over π W) :
    PairBase G (π.val.base ⁻¹' W) (π.val.base ⁻¹' Z) := by
  have k := a.enlarge (Branches.analytic_union h.left h.right) h.dense subset_union_left
  exact ⟨a.source,a.sourceReduced,analytic_preimage h.left π,analytic_preimage h.right π,
    k.dense,smooth_preimage k h.outside⟩

theorem lift_stages [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : PairBase R W Z) (d : Side i W Z) (h : SmoothOff R W)
    (t : Steps ρ (i.val.base ⁻¹' W) n) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧ IsComplexManifold G ∧
      Nonempty (Square i ρ π) := by
  obtain ⟨G,π,g,⟨D⟩⟩ := extend_steps t i a.space a.reduced a.left a.dense_left
    d.covers h subset_rfl
  exact ⟨G,π,g,D.manifold (g.over a.left a.dense_left) d.covers h k,⟨D⟩⟩

theorem lift_id_left {u : Q ⟶ G} (D : Square i (𝟙 T) π) (E : Square D.lift ρ u) :
    Nonempty (Square i ρ (u ≫ π)) := by
  have a := D.compose E
  rw [Category.comp_id] at a
  exact ⟨a⟩

theorem lift_id_right {u : Q ⟶ G} (D : Square i ρ π) (E : Square D.lift (𝟙 S) u) :
    Nonempty (Square i ρ (u ≫ π)) := by
  have a := D.compose E
  rw [Category.id_comp] at a
  exact ⟨a⟩

theorem composite_steps {u : Q ⟶ G} (a : Steps π W n) (e : Steps u (π.val.base ⁻¹' Z) m) :
    Steps (u ≫ π) (W ∪ Z) (n+m) :=
  (a.enlarge subset_union_left).comp (e.enlarge (preimage_mono subset_union_right))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
