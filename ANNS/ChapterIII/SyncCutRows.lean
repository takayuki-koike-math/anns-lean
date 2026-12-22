module

public import ANNS.ChapterIII.SyncCut

/-! # ANNS III.2.71–72. Agreements of coefficients and boundary lists on the two sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)

/-- Restrict each label to a hypersurface without changing its position. -/
def onSlice (M : FiniteIdeal R) (α : List (Set R.space)) : List (Set M.ideal.object.space) :=
  α.map (preimage M.ideal.inclusionMap.val.base)

theorem onSlice_map (M : FiniteIdeal R) (ℱ : ι → Set R.space) (w : List ι) :
    onSlice M (w.map ℱ) = w.map (inverse M.ideal.inclusionMap ℱ) := by
  rw [onSlice,List.map_map]
  rfl

theorem Pairs.Keeps.cut (v : a.Keeps A B) (M : FiniteIdeal R) (H₁ : FiniteIdeal S) :
    (a.cut M H₁).Keeps (A.pull M.ideal.inclusionMap) (B.pull H₁.ideal.inclusionMap) := by
  rintro J l r _ _ ⟨G,i,j,p,hi,hj,b,h,k⟩
  rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,h,k,FiniteIdeal.pull_comp,
    FiniteIdeal.pull_comp,v b]

theorem Pairs.Fixed.cut (v : a.Fixed Z W) (M : FiniteIdeal R) (H₁ : FiniteIdeal S) :
    (a.cut M H₁).Fixed (M.ideal.inclusionMap.val.base ⁻¹' Z)
      (H₁.ideal.inclusionMap.val.base ⁻¹' W) := by
  rintro J l r _ _ ⟨G,i,j,p,hi,hj,b,h,k⟩
  change (l ≫ M.ideal.inclusionMap).val.base ⁻¹' Z =
    (r ≫ H₁.ideal.inclusionMap).val.base ⁻¹' W
  rw [h,k]
  exact congrArg (fun X => p.val.base ⁻¹' X) (v b)

theorem Rows.cut (v : Rows a α β) (M : FiniteIdeal R) (H₁ : FiniteIdeal S) :
    Rows (a.cut M H₁) (onSlice M α) (onSlice H₁ β) :=
  v.map _ _ rfl rfl (fun _ _ _ _ p => p.cut M H₁)

theorem SliceData.related_start (p : Mutual a) (h : IsComplexManifold R)
    (g : IsComplexManifold S) (v : a.Keeps M H₁) :
    Related (start M) (start H₁) a (a.cut M H₁) := by
  refine ⟨h,g,p,v,?_⟩
  intro G J i j hi hj q u l r t w
  change (a.cut M H₁).relates (l ≫ 𝟙 _) (r ≫ 𝟙 _)
  rw [Category.comp_id,Category.comp_id]
  exact ⟨_,_,_,u,hi,hj,q,t,w⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
