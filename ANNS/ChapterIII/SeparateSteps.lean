module

public import ANNS.ChapterIII.SeparateSmooth

/-! # ANNS III.2.71–72. Simultaneous extension of two local resolutions of a reduced space -/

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

/-- The two local resolutions can be completely unrelated. No common
embedding of the ambient space in a manifold is assumed. -/
theorem pair_steps (a : PairBase R W Z) (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (i.val.base ⁻¹' W) n) (v : Steps σ (b.val.base ⁻¹' Z) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (W ∪ Z) (n+m) ∧
      IsComplexManifold G ∧ Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) := by
  obtain ⟨U,p,q,r,s,rfl,rfl,e,h,t⟩ := split_steps u k
  obtain ⟨G,π,y,⟨D⟩⟩ := e i a.space a.reduced a.left a.dense_left f.covers subset_rfl
  have mπ := y.over a.left a.dense_left
  obtain ⟨B⟩ := avoid_square mπ g.avoids
  have ht : Steps q (D.lift.val.base ⁻¹' (π.val.base ⁻¹' W)) s := by
    rwa [← D.compare_set]
  have hv : Steps σ (B.lift.val.base ⁻¹' (π.val.base ⁻¹' Z)) m := by
    rw [← B.compare_set]
    exact v
  obtain ⟨Q,τ,z,hQ,⟨E⟩,⟨F⟩⟩ :=
    pair_smooth_left (a.pull mπ) (f.above D) (g.above B) h ht hv k l
  refine ⟨Q,τ ≫ π,?_,hQ,⟨D.compose E⟩,lift_id_left B F⟩
  rw [Nat.add_assoc]
  exact (y.enlarge subset_union_left).comp z

theorem pair_normal (a : PairBase R W Z) (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (i.val.base ⁻¹' W) n) (v : Steps σ (b.val.base ⁻¹' Z) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N)
    (c : Simple S (ρ.val.base ⁻¹' (i.val.base ⁻¹' W)))
    (d : Simple N (σ.val.base ⁻¹' (b.val.base ⁻¹' Z))) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (W ∪ Z) (n+m) ∧
      IsComplexManifold G ∧ Simple G (π.val.base ⁻¹' (W ∪ Z)) ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) := by
  obtain ⟨G,π,t,hG,⟨D⟩,⟨B⟩⟩ := pair_steps a f g u v k l
  refine ⟨G,π,t,hG,?_,⟨D⟩,⟨B⟩⟩
  rw [preimage_union]
  exact simple_disjoint (D.simple hG a.left f.covers c) (B.simple hG a.right g.covers d)
    (Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp f.disjoint hx hy)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
