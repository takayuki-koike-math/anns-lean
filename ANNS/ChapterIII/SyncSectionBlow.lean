module

public import ANNS.ChapterIII.SyncSectionChart

/-! # ANNS III.2.71–72. Blowing up the image of the coefficient center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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
variable {p : Problem R} {q : Problem P} {J₀ : FiniteIdeal P} {Λ : Comparisons P} {Y₀ : Set P.space}

namespace SliceData

theorem SectionOf.blow (v : SectionOf n x p q) (b : Stage φ F)
    (a : AlongCenter q.ideal.ideal F (factorial (n+1))) (z : Labelled P q.boundary)
    (w : Respects P q.boundary F) (w₀ : q.family.Fixed F) :
    (sectionOf n).Realizes (n+1) x p q (.blow b) (q.ideal.up b a) := by
  obtain ⟨C,c,he⟩ := v.coefficients
  obtain ⟨ι,_,ℱ,u,hz,hw⟩ := v.axes
  let Y := x.map.val.base ⁻¹' F
  have s : Smooth x.equation.ideal.object Y := smooth_pull x.map b.smooth
  have d : Dense Yᶜ := dense_open x.map b.over.downstairs
  have t : AlongCenter (C.pull x.equation.ideal.inclusionMap).ideal Y (factorial (n+1)) := by
    rw [he]
    exact a.restrict x.map
  have r : Respects R (x.equation.ideal.support ∪ selected ℱ Finset.univ)
      (x.equation.ideal.inclusionMap.val.base '' Y) :=
    u.lift_respects c.equation s.1 (Respects.mono (z.pull_center w x.map) hw)
  obtain ⟨T,π,p₀,_⟩ := RegularCenter.step c.manifold (smooth_image x.equation s)
    (c.dense.mono (compl_subset_compl.mpr (inside_ambient x.equation Y)))
  have e := (c.centre s).mp t
  obtain ⟨l,y,hl,hE⟩ := c.induced s d t p₀
  obtain ⟨j,hj,ej,hy⟩ := FiniteIdeal.stage_chart b y he a t
  have fix : p.family.Fixed (x.center F) := Marked.Linked.fixed v.linked v.keeps w₀
  let x₁ : SliceData T U := ⟨x.equation.up p₀ (c.along_contact e),j,hj⟩
  refine ⟨T,π,1,.blow p₀,x₁,p.ideal.up p₀ e,
    Lifts.blow (D := rule) (c := p₀) (f := b)
      ⟨rfl,⟨l,hl,ej⟩,Route.blow_follow p₀ (c.along_contact e)⟩,
    ⟨History.blow p₀ fix (by rw [hz]; exact r),Route.blow_follow p₀ e⟩,?_⟩
  rw [Problem.up_blow,Problem.up_blow]
  refine ⟨⟨_,c.up p₀ e,hE.trans hy⟩,
    ⟨Option ι,inferInstance,_,u.augmented_up c.equation p₀ (c.along_contact e) r,?_,?_⟩,
    slice_preimage hl ej v.target,Comparisons.Generated.blow v.generated c.manifold p₀ fix,
    Comparisons.Keeps.up v.keeps v.generated c.manifold p₀ fix (c.along_contact e),
    Marked.Linked.carry v.linked v.generated (.blow p₀) hl ej⟩
  · dsimp only [x₁]
    rw [hz,← u.augmented_preimage c.equation p₀ (c.along_contact e)]
  · dsimp only [x₁]
    rw [u.forget.selected_after]
    exact slice_preimage hl ej (slice_center_preimage F hw)

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
