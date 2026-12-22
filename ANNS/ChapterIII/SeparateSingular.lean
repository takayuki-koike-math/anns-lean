module

public import ANNS.ChapterIII.SeparateIdeal

/-! # ANNS III.2.71–72. Disjoint parts of the singular locus without a global embedding -/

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
variable [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]
open Reduction

theorem split_singular (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z) :
    PairBase R W Z :=
  ⟨h,hr,hw,hz,by rw [← e]; exact dense_outside h hr,
    by rw [← e]; exact singular_smooth_off R⟩

theorem Side.singular_eq (f : Side i W Z) (e : singular R = W ∪ Z) :
    singular T = i.val.base ⁻¹' W := by
  rw [← SingularLocus.preimage_open i,e]
  ext x
  exact or_iff_left (f.avoids ⟨x,rfl⟩)

theorem singular_steps (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (singular T) n) (v : Steps σ (singular L) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (singular R) (n+m) ∧
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) := by
  rw [f.singular_eq e] at u
  rw [g.singular_eq (e.trans (union_comm _ _))] at v
  obtain ⟨G,π,t,hG,D,B⟩ := pair_steps (split_singular h hr hw hz e) f g u v k l
  rw [← e] at t
  have a := t.over (theorem_2_52 h).2.1 (dense_outside h hr)
  exact ⟨G,π,t,hG,a,iso_regular a,D,B⟩

theorem singular_normal (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (singular T) n) (v : Steps σ (singular L) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N)
    (c : Simple S (ρ.val.base ⁻¹' singular T)) (d : Simple N (σ.val.base ⁻¹' singular L)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (singular R) (n+m) ∧
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple G (π.val.base ⁻¹' singular R) ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) := by
  rw [f.singular_eq e] at u c
  rw [g.singular_eq (e.trans (union_comm _ _))] at v d
  obtain ⟨G,π,t,hG,s,D,B⟩ := pair_normal (split_singular h hr hw hz e) f g u v k l c d
  rw [← e] at t s
  have a := t.over (theorem_2_52 h).2.1 (dense_outside h hr)
  exact ⟨G,π,t,hG,a,iso_regular a,s,D,B⟩

theorem singular_log (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : LogResolution (singularIdeal T) ρ) (v : LogResolution (singularIdeal L) σ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution (singularIdeal R) π ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) :=
  pair_resolution (split_singular h hr hw hz e) ((singular_support h).trans e) f g
    (by rwa [singular_ideal_pull]) (by rwa [singular_ideal_pull])

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
