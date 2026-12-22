module

public import ANNS.ChapterIII.SyncPassage

/-! # ANNS III.2.71–72. Recovering the actual blowups between any two positions -/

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
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}

theorem Retains.passage (x : Retains r K) (y : Within r Z) :
    Passage K Z (Vertex.start R) ⟨T,π⟩ (events r) := by
  induction r with
  | chart i => exact .done ⟨i,inferInstance,Category.comp_id _,x⟩
  | blow b =>
    refine .more (Jump.refl _ (Vertex.start _)) ?_ (.done ?_)
    · rw [Event.first_support]; exact y
    · simp only [Event.after,Event.first,Category.comp_id]
      exact .refl _ _
  | @comp R T N π τ k l r t ih it =>
    have h := (it x.2 y.2).under π
    simp only [Vertex.under,Vertex.start,Category.id_comp] at h
    exact (ih x.1 y.1).append h

theorem Event.first_under (a : Event R) :
    under a.proj (first a.stage) = a := by simp [under,first]

theorem Event.map_under (l : List (Event T)) (f : T ⟶ R) (g : R ⟶ P) :
    (l.map (under f)).map (under g) = l.map (under (f ≫ g)) := by
  simp only [List.map_map,Function.comp_def,under_comp]

namespace Passage

theorem route (a : Passage K Z u v as₀) :
    ∃ (q : v.obj ⟶ u.obj) (n : ℕ) (r : Route q n),
      q ≫ u.proj = v.proj ∧ Retains r (u.proj.val.base ⁻¹' K) ∧
      Within r (u.proj.val.base ⁻¹' Z) ∧ (events r).map (Event.under u.proj) = as₀ := by
  induction a with
  | done j =>
    obtain ⟨i,hi,e,f⟩ := j
    exact ⟨i,0,.chart i,e,f,trivial,rfl⟩
  | @more x y a l j h t ih =>
    obtain ⟨i,hi,e,f⟩ := j
    change i ≫ x.proj = a.proj at e
    obtain ⟨q,n,r,d,b,c,p⟩ := ih
    change q ≫ a.blow ≫ a.proj = y.proj at d
    have g : a.center ⊆ a.proj.val.base ⁻¹' Z := image_subset_iff.mp h
    refine ⟨_,_,(Route.chart i).comp ((Route.blow a.stage).comp r),?_,⟨f,trivial,?_⟩,
      ⟨trivial,?_,?_⟩,?_⟩
    · rw [Category.assoc,e,Category.assoc]; exact d
    · change Retains r ((a.blow ≫ i ≫ x.proj).val.base ⁻¹' K)
      rw [e]; exact b
    · change a.center ⊆ (i ≫ x.proj).val.base ⁻¹' Z
      rw [e]; exact g
    · change Within r ((a.blow ≫ i ≫ x.proj).val.base ⁻¹' Z)
      rw [e]; exact c
    · rw [events,events,List.nil_append,Event.map_under,e,events,events,List.singleton_append,
        List.map_cons,Event.first_under,Event.map_under]
      exact congrArg (List.cons a) p

theorem initial (a : Passage K Z (Vertex.start R) v as₀) :
    ∃ (k : ℕ) (r : Route v.proj k), Retains r K ∧ Within r Z ∧ events r = as₀ := by
  have t := a.route
  simp only [Vertex.start,Category.comp_id] at t
  obtain ⟨q,k,r,h,f,g,e⟩ := t
  subst q
  exact ⟨_,r,f,g,by simpa [show Event.under (𝟙 R) = id from funext Event.under_id] using e⟩

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
