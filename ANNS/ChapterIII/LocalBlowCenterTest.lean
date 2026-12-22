module

public import ANNS.ChapterIII.LocalBlowSubsequence
public import ANNS.ChapterIII.PrincipalStalks
public import ANNS.ChapterIII.SmoothStagePoint

/-! # III.2.72. Testing a local lift by a single center on a partial lift -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened
variable {R T N B P : LocRingSpC} {n : ℕ} {A : Set B.space} {W : Set R.space}
  {π : T ⟶ R} {i : R ⟶ B} {f : N ⟶ B} {x : N.space}

/-- A principal stalk gives a lift near the specified source point. -/
theorem lift_stage_at {Z : Set R.space} (b : Stage π Z)
    {v : N ⟶ R} (h : IsComplexManifold N) (d : Dense (v.val.base ⁻¹' Zᶜ))
    (a : ((extendIdeal v (vanishing R Z)).atPoint x).IsPrincipal) :
    LocalLift π v x := by
  let I := vanishing R Z
  have fg := extend_finite v (theorem_2_163 b.over.target b.over.analytic).1
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp a
  obtain ⟨U,hx,s,_,g⟩ := LocalEquation.neighborhood
    ((extendIdeal v I).finite_iff.mp fg x) hz
  let j := inclusion N U
  have m := manifold j h
  have t : Modules.Invertible (extendIdeal (j ≫ v) I).asModule := by
    rw [extend_comp]
    apply invertible_of_principal_stalks m (extend_finite j fg)
    · rw [extend_support,extend_support,support_vanishing b.over.analytic]
      exact dense_open j d
    intro y
    exact (principal_open j y).mpr ⟨⟨_,g y⟩⟩
  obtain ⟨u,e,_⟩ := (StrictBlowup.RegularCenter.universal b).universal
    (j ≫ v) (example_2_31_i m) t
  exact ⟨_,j,u,OpenLift.incl_open _ _,⟨⟨x,hx⟩,rfl⟩,e⟩

/-- A partial lift exists on a neighborhood of x, and the next center
pulls back to a nonprincipal ideal at x on this very neighborhood. -/
def NonprincipalAt (i : R ⟶ B) (Z : Set R.space) (f : N ⟶ B) (x : N.space) : Prop :=
  ∃ (L : LocRingSpC) (j : L ⟶ N) (y : L.space) (v : L ⟶ R),
    LocallyRingedSpace.IsOpenImmersion j.val ∧ j.val.base y = x ∧ v ≫ i = j ≫ f ∧
      ¬ ((extendIdeal v (vanishing R Z)).atPoint y).IsPrincipal

theorem nonprincipal_single {Z : Set R.space} (b : Stage π Z)
    (h : IsComplexManifold N) (d : Dense (f.val.base ⁻¹' Aᶜ)) (r : Z ⊆ i.val.base ⁻¹' A)
    (p : LocalLift i f x) (q : ¬ LocalLift (π ≫ i) f x) : NonprincipalAt i Z f x := by
  obtain ⟨L,j,v,hj,⟨y,e⟩,l⟩ := p
  refine ⟨L,j,y,v,hj,e,l,fun t => ?_⟩
  have k : Dense (v.val.base ⁻¹' Zᶜ) := by
    apply (dense_open j d).mono
    intro z hz a
    have u : (v ≫ i).val.base z ∈ A := r a
    rw [l] at u
    exact hz u
  obtain ⟨S,m,u,hm,⟨z,hz⟩,c⟩ := lift_stage_at b (manifold j h) k t
  refine q ⟨S,m ≫ j,u,comp_open m j,⟨z,?_⟩,?_⟩
  · exact (congrArg j.val.base hz).trans e
  rw [← Category.assoc,c,Category.assoc,l,Category.assoc]

/-- Split a finite factorization at the failed stage. The prefix and suffix
are factorizations over the prescribed set. Their lengths sum to n-1. -/
def CenterFailure (i : R ⟶ B) (π : T ⟶ R) (W : Set R.space) (n : ℕ)
    (f : N ⟶ B) (x : N.space) : Prop :=
  ∃ (P Q : LocRingSpC) (σ : P ⟶ R) (β : Q ⟶ P) (τ : T ⟶ Q)
    (Z : Set P.space) (k r : ℕ),
    k+1+r = n ∧ Steps σ W k ∧ Stage β Z ∧ Z ⊆ σ.val.base ⁻¹' W ∧
    Steps τ ((β ≫ σ).val.base ⁻¹' W) r ∧ τ ≫ β ≫ σ = π ∧
    NonprincipalAt (σ ≫ i) Z f x

theorem center_failure (t : Steps π W n) (h : IsComplexManifold N)
    (d : Dense (f.val.base ⁻¹' Aᶜ)) (r : W ⊆ i.val.base ⁻¹' A)
    (p : LocalLift i f x) (q : ¬ LocalLift (π ≫ i) f x) :
    CenterFailure i π W n f x := by
  induction t generalizing B with
  | iso a =>
    obtain ⟨e,rfl⟩ := iso_of_empty a
    obtain ⟨L,j,v,hj,hy,l⟩ := p
    exact (q ⟨L,j,v ≫ e.inv,hj,hy,by simp only [Category.assoc,Iso.inv_hom_id_assoc,l]⟩).elim
  | @single R T π W Z b z =>
    refine ⟨R,T,𝟙 _,π,𝟙 _,Z,0,0,rfl,Steps.identity b.over.target b.over.targetReduced _,
      b,z,Steps.identity b.over.source b.over.sourceReduced _,by simp only [Category.id_comp,Category.comp_id],?_⟩
    rw [Category.id_comp]
    exact nonprincipal_single b h d (z.trans r) p q
  | @comp R T S φ ψ W m n a b u v =>
    by_cases c : LocalLift (φ ≫ i) f x
    · rw [Category.assoc] at q
      obtain ⟨P,Q,σ,β,τ,Z,k,l,s,g,w,j,e,y,t⟩ := v d (preimage_mono r) c q
      refine ⟨P,Q,σ ≫ φ,β,τ,Z,m+k,l,by omega,a.comp g,w,j,e,?_,?_⟩
      · rw [← y]
        simp only [Category.assoc]
      rwa [Category.assoc]
    obtain ⟨P,Q,σ,β,τ,Z,k,l,s,g,w,j,e,y,t⟩ := u d r p c
    refine ⟨P,Q,σ,β,ψ ≫ τ,Z,k,l+n,by omega,g,w,j,e.comp ?_,?_,t⟩
    · rw [← y] at b
      exact b
    rw [Category.assoc,y]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
