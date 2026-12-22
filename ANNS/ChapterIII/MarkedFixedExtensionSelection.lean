module

public import ANNS.ChapterIII.MarkedFixedExtensionChain

/-! # ANNS III.2.71–72. Selecting an old label and resolving the invariant joint ideal in one lower dimension. -/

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
variable {Y₀ : Set R.space}

theorem fixed_of_label (v : Boundary ℱ) (l : Γ.Labels ℱ) {F : Finset ι} (h : p ∉ F) :
    FixedLabel Γ (ℱ p) (selected ℱ F) := by
  refine ⟨F,inferInstance,_,?_,l p,fun i => l i.val,selected_subtype ℱ F⟩
  have e : augmented (ℱ p) (fun j : F => ℱ j.val) = ℱ ∘ attachIndex p F h := by
    funext i
    cases i <;> rfl
  rw [e]
  exact v.reindex _

namespace FixedExtension

theorem from_selection (u : Boundary ℱ) (l : Γ.Labels ℱ) (D : Finset ι) :
    FixedExtension Γ ∅ D.card (selected ℱ D) := by
  induction D using Finset.induction_on with
  | empty =>
    have e : selected ℱ ∅ = ∅ := by ext x; simp [selected]
    rw [e,Finset.card_empty]
    exact .base (FixedBoundary.empty Γ u.manifold)
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi,selected_insert]
    exact .add (fixed_of_label u l hi) ih

theorem of_boundary (z : FixedBoundary Γ Z) : ∃ k, FixedExtension Γ ∅ k Z := by
  obtain ⟨ι,h,F,v,l,rfl⟩ := z
  exact ⟨_,from_selection v l _⟩

theorem split (u : FixedExtension Γ Y₁ (k+1) Z) :
    ∃ (M : FiniteIdeal R) (U : Set R.space), SimpleEquation M ∧ Γ.Keeps M ∧
      FixedLabel Γ M.ideal.support U ∧ FixedExtension Γ Y₁ k U ∧ Z = M.ideal.support ∪ U := by
  cases u with
  | add v t =>
    obtain ⟨M,w,c,e⟩ := v.equation
    rw [← e] at v ⊢
    exact ⟨M,_,w,c,v,t,rfl⟩

end FixedExtension

theorem FixedLabel.joint (u : FixedLabel Γ M.ideal.support Z)
    (t : SimpleEquation M) (A : FiniteIdeal R) (w : EquivariantMaximal d)
    (g : Γ.Generated) (p : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ ↑(d+1))
    (hc : IsCompact K) (hn : 0 < n) :
    EquivariantResolution Γ (M.ideal.support ∪ Z) (A.joint n M) n K := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨ι,a,D,b,h,v,rfl⟩ := u
  have f : Γ.Keeps M := Comparisons.Keeps.of_support h b.manifold t
  exact (FiniteIdeal.joint_contact (M := M) A m b.manifold t).invariant_step
    b w hd hc g f (p.joint f _) v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
