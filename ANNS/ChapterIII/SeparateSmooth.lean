module

public import ANNS.ChapterIII.SeparateLaws

/-! # ANNS III.2.71–72. Resolving the other side before the manifold steps -/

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

/-- Once T is smooth, resolve the entire second part and then the first part.
All overlaps are identified, including the regions where the maps are isomorphisms. -/
theorem pair_smooth_left (a : PairBase R W Z) (f : Side i W Z) (g : Side b Z W)
    (h : IsComplexManifold T) (u : Steps ρ (i.val.base ⁻¹' W) n)
    (v : Steps σ (b.val.base ⁻¹' Z) m) (k : IsComplexManifold S)
    (l : IsComplexManifold N) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (W ∪ Z) (n+m) ∧
      IsComplexManifold G ∧ Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) := by
  have hs := smooth_on_side (i := i) a.outside f.covers h
  obtain ⟨G,π,y,hG,⟨B⟩⟩ := lift_stages a.swap g hs v l
  have mπ := y.over a.right a.swap.dense_left
  obtain ⟨D⟩ := avoid_square mπ f.avoids
  have ha := (a.swap.pull mπ).swap
  have ht : Steps ρ (D.lift.val.base ⁻¹' (π.val.base ⁻¹' W)) n := by
    rw [← D.compare_set]
    exact u
  obtain ⟨Q,τ,z,hQ,⟨E⟩⟩ := lift_stages ha (f.above D) (smooth_off hG _) ht k
  have mτ := z.over ha.left ha.dense_left
  obtain ⟨F⟩ := avoid_square mτ (g.above B).avoids
  refine ⟨Q,τ ≫ π,?_,hQ,lift_id_left D E,lift_id_right B F⟩
  rw [union_comm,Nat.add_comm]
  exact composite_steps y z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
