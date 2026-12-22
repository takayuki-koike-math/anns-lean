module

public import ANNS.ChapterIII.SeparationRun

/-! # ANNS III.2.71–72. Finite separation by intrinsic blow-ups with a bound on the length -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

/-- Any conclusion about the marked set on a disjoint union can
be used on the full inverse image of the marks at the last stage. -/
theorem by_count (P : ∀ T : LocRingSpC, Set T.space → Prop)
    (finish : ∀ {ι : Type} [Fintype ι] {R : LocRingSpC} {D : ι → Set R.space} {A : Finset ι},
      Boundary D → seam D A = ∅ → P (unionSpace D A) (marked D A)) (N : ℕ) :
    ∀ {ι : Type} [Fintype ι] {R : LocRingSpC} {D : ι → Set R.space} {A : Finset ι},
      Boundary D → (pending (faces D) A).ncard = N →
      ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ), Run f n ∧ 2*n ≤ N ∧
        P T (f.val.base ⁻¹' marked D A) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ι _ R D A h he
    by_cases hu : seam D A = ∅
    · exact ⟨_,𝟙 _,0,.stop (smooth_union h hu),by omega,finish h hu⟩
    obtain ⟨i,j,hp⟩ := pair_choice hu
    have hc : ({i,j} : Finset ι) ⊆ A := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hp.1
      exact hp.2.1
    have hn := two (show i ≠ j from hp.2.2.1)
    obtain ⟨T,π,q,_,k,t,_,d,em,es⟩ := transform h hc hn
    have hb := decrease hp t
    rw [he] at hb
    obtain ⟨S,g,n,r,hl,hm⟩ := ih (pending (faces (upstairs π D {i,j})) (carried A)).ncard
      (by omega) k (A := carried A) rfl
    refine ⟨S,g ≫ q,n+1,.step d (pair_center h hp) (center_singular h hc hn) es r,by omega,?_⟩
    rw [← em] at hm
    exact hm

theorem finite_separation [Fintype ι] (h : Boundary D) (A : Finset ι) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ),
      2*n ≤ (pending (faces D) A).ncard ∧ Run f n ∧ IsComplexManifold T ∧
      Steps f (singular (unionSpace D A)) n ∧ Over f (singular (unionSpace D A)) := by
  obtain ⟨T,f,n,r,hl,_⟩ := by_count (fun _ _ => True) (by intros; trivial)
    (pending (faces D) A).ncard h (A := A) rfl
  exact ⟨T,f,n,hl,r,r.smooth,r.steps,r.over (complex h A) (red h A)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
