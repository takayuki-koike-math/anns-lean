module

public import ANNS.ChapterIII.SyncCallDense

/-! # ANNS III.2.71–72. Intrinsic removal of the components contained in the marked locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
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
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}

def whole {X : Type} [TopologicalSpace X] (Z K : Set X) : Set X :=
  Z \ closure (Z \ K)

theorem whole_subset {X : Type} [TopologicalSpace X] (Z K : Set X) :
    whole Z K ⊆ K := by
  intro z e
  exact not_not.mp (fun f => e.2 (subset_closure ⟨e.1,f⟩))

theorem preimage_whole {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (g : IsOpenMap f) (h : Continuous f) (Z K : Set X) :
    f ⁻¹' whole Z K = whole (f ⁻¹' Z) (f ⁻¹' K) := by
  rw [whole,preimage_sdiff,g.preimage_closure_eq_closure_preimage h,preimage_sdiff,whole]

theorem Pairs.Fixed.whole (u : a.Fixed Z W) (v : a.Fixed K E) :
    a.Fixed (Synchronization.whole Z K) (Synchronization.whole W E) := by
  intro G i j hi hj t
  rw [preimage_whole (f := i.val.base) hi.base_open.isOpenMap i.val.base.hom.continuous,
    preimage_whole (f := j.val.base) hj.base_open.isOpenMap j.val.base.hom.continuous,u t,v t]

theorem fixed_whole (u : Γ.Fixed Z) (v : Γ.Fixed K) : Γ.Fixed (whole Z K) := by
  intro G i j hi hj t
  rw [preimage_whole (f := i.val.base) hi.base_open.isOpenMap i.val.base.hom.continuous,
    preimage_whole (f := j.val.base) hj.base_open.isOpenMap j.val.base.hom.continuous,u t,v t]

open Components in
theorem whole_stage (h : IsComplexManifold R) (w : SimpleEquation M)
    (v : AnalyticSubset R Z) :
    ∃ (b : Stage (𝟙 R) (whole M.ideal.support Z))
      (a : AlongCenter M.ideal (whole M.ideal.support Z) 1),
      (M.up b a).ideal.support = closure (M.ideal.support \ Z) := by
  let H := interior (M.ideal.inclusionMap.val.base ⁻¹' Z)
  let F := M.ideal.inclusionMap.val.base '' H
  have c : IsClopen H := open_part (w.manifold h) (analytic_preimage v _)
  have e : F ⊆ Z := (image_mono interior_subset).trans (image_preimage_subset _ _)
  have p : M.ideal.support \ F = closure (M.ideal.support \ Z) :=
    (outside_open_part M Z).antisymm
      (closure_minimal (sdiff_subset_sdiff Subset.rfl e) (closed_remainder M c.isOpen))
  have r : F = whole M.ideal.support Z := by
    rw [whole,← p]
    refine Subset.antisymm (fun y hy => ⟨inside_ambient M H hy,fun t => t.2 hy⟩) ?_
    exact fun y hy => not_not.mp (fun n => hy.2 ⟨hy.1,n⟩)
  rw [← r]
  obtain ⟨b,a,_,f⟩ := w.clopen_stage h c
  exact ⟨b,a,f.trans p⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
