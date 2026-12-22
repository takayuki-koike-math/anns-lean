module

public import ANNS.ChapterIII.MarkedLocalAxisSquare

/-! # ANNS III.2.71–72. Permissible blow-ups preserve local transverse maximal contact. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {κ : O₂ ⟶ O₁} {u₁ : O ⟶ O₂} {Z₃ : Set O₁.space} {G₂ : FiniteIdeal L}
attribute [local instance] LocalAxis.immersion
variable {c : LocalAxis A n ℱ}

theorem AxesNear.blow [Fintype ι] (w : AxesNear A n ℱ) (d : Boundary ℱ)
    (b : Stage π Z) (a : AlongCenter A.ideal Z (n+1)) (o : CompatibleCenter ℱ Z) :
    AxesNear (A.up b a) n (after π ℱ Z) := by
  intro y hy
  obtain ⟨u,e⟩ := w _ (a.locus_up d.manifold A.finite b hy)
  obtain ⟨L,q,⟨s⟩⟩ := inverse_image u.incl π
  have t := stage_pull s b
  have f : AlongCenter (A.pull u.incl).ideal (u.incl.val.base ⁻¹' Z) (n+1) :=
    a.restrict u.incl
  have r := CoefficientTransform.start u.contact
  have v := r.along_contact f
  refine ⟨⟨L,s.lift,s.immersion,RegularCenter.manifold u.smooth t,
    u.eqn.up t v,?_,?_⟩,s.above e⟩
  · rw [← FiniteIdeal.up_square s b t rfl rfl a f]
    exact (r.up t f).contact
  rw [after_square s]
  exact u.snc.incident_up u.contact.toSimpleEquation t v (o.restrict u.incl)

/-- Contact is required locally at points of the cosupport. Only the old
boundary labels have to be invariant globally. -/
def LocalAxes : InvariantCondition := fun R Γ Z A k =>
  ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (F : ι → Set R.space), k = n+1 ∧
    Boundary F ∧ Γ.Labels F ∧ selected F Finset.univ = Z ∧ AxesNear A n F

theorem LocalAxes.initial (Γ : Comparisons R) (h : IsComplexManifold R)
    (p : 0 < n) (v : MaximalOrder A.ideal n) : LocalAxes R Γ ∅ A n := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl _) p)
  | succ n =>
    refine ⟨n,Empty,inferInstance,_,rfl,Monomial.empty_boundary h,fun i => i.elim,?_,
      AxesNear.initial h v⟩
    ext x
    simp [selected]

theorem LocalAxes.stable : Stable LocalAxes := by
  constructor
  · rintro R T Γ Z A k ⟨n,ι,t,F,rfl,b,l,rfl,u⟩ g _ _ i hi
    exact ⟨n,ι,t,_,rfl,b.restrict i,l.pull g (.chart i),selected_inverse i F _,u.restrict i⟩
  rintro R T Γ Z W A k π ⟨n,ι,t,F,rfl,b,l,rfl,u⟩ g _ _ s a w p
  have f := w b Subset.rfl
  exact ⟨n,Option ι,inferInstance,_,rfl,b.adapted f s,
    l.after_blow g s p,b.selected_after π W,u.blow b s a f⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
