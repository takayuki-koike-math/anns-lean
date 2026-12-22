module

public import ANNS.ChapterIII.SyncMatching

/-! # ANNS III.2.71–72. Simultaneous open restrictions and corresponding blowups preserve comparison by open charts -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}

namespace Pairs
variable {A₀ : Pairs R S}

theorem Generated.chart (e : A₀.Generated)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (ρ : L ⟶ S) [LocallyRingedSpace.IsOpenImmersion ρ.val] : (A₀.carry π ρ).Generated := by
  intro G f f' k w r
  obtain ⟨P,i,j,p,hi,hj,m,l,t⟩ := e w ((Route.chart ρ).comp r)
  let U := pre i (imageOpen π ⊤) ⊓ pre j (imageOpen ρ ⊤)
  let q := inclusion P U
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ i).val := comp_open q i
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ j).val := comp_open q j
  obtain ⟨u,hu,a⟩ := sub_open (q ≫ i) π (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,_,e⟩ := x.property.1
    exact ⟨l,e⟩)
  obtain ⟨v,hv,b⟩ := sub_open (q ≫ j) ρ (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,_,e⟩ := x.property.2
    exact ⟨l,e⟩)
  have hr : range p.val.base ⊆ range q.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨f.val.base z,trivial,map_comp _ _ l z⟩,⟨f'.val.base z,trivial,map_comp _ _ t z⟩⟩
  let g := OpenLift.factor q p hr
  have hg : g ≫ q = p := OpenLift.factor_comp _ _ _
  have := OpenLift.mono π
  have := OpenLift.mono ρ
  refine ⟨P.restrict U,u,v,g,hu,hv,?_,?_,?_⟩
  · change A₀.relates (u ≫ π) (v ≫ ρ)
    rw [a,b]
    exact A₀.precomp m q
  · apply (cancel_mono π).mp
    rw [Category.assoc,a,← Category.assoc,hg,l]
  · apply (cancel_mono ρ).mp
    rw [Category.assoc,b,← Category.assoc,hg,t]

theorem Generated.left_chart (e : a.Generated)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] : (a.left π).Generated := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 S : S ⟶ S).val := iso_open (Iso.refl S)
  have h : (a.carry π (𝟙 S)).Generated := e.chart π (𝟙 S)
  rwa [carry,right_id] at h

theorem Generated.right_chart (e : a.Generated)
    (ρ : L ⟶ S) [LocallyRingedSpace.IsOpenImmersion ρ.val] : (a.right ρ).Generated := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  have h : (a.carry (𝟙 R) ρ).Generated := e.chart (𝟙 R) ρ
  rwa [carry,left_id] at h

/-- The two blowups over corresponding open subspaces have
the same restricted map. -/
theorem common (b : Stage π Z) (c : Stage ρ W)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (v : i.val.base ⁻¹' Z = j.val.base ⁻¹' W) :
    ∃ (P : LocRingSpC) (q : P ⟶ G), Nonempty (Square i q π) ∧ Nonempty (Square j q ρ) := by
  obtain ⟨P,q,⟨D⟩⟩ := inverse_image i π
  have h : BlowsUp (extendIdeal j (vanishing S W)) q := by
    rw [IdentityGluing.vanishing_pull,← v]
    exact RegularCenter.universal (stage_pull D b)
  exact ⟨P,q,⟨D⟩,RegularCenter.comparison (RegularCenter.universal c) j h⟩

theorem Generated.blow (e : a.Generated) (h : IsComplexManifold S)
    (b : Stage π Z) (c : Stage ρ W) (v : a.Fixed Z W) :
    (a.carry π ρ).Generated := by
  intro G f g k w r
  obtain ⟨P,i,j,p,hi,hj,m,l,t⟩ := e w ((Route.blow c).comp r)
  obtain ⟨Q,q,⟨u⟩,⟨u'⟩⟩ := common b c (v m)
  obtain ⟨d,hd,hq⟩ := factor_squares u l
  refine ⟨Q,u.lift,u'.lift,d,u.immersion,u'.immersion,?_,hd.symm,?_⟩
  · change a.relates (u.lift ≫ π) (u'.lift ≫ ρ)
    rw [u.comm,u'.comm]
    exact a.precomp m q
  · symm
    apply r.cancel_stage h c
    rw [Category.assoc,u'.comm,← Category.assoc,hq,t]

end Pairs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
