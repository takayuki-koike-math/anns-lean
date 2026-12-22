module

public import Oka.HyperFiniteSum

/-! Finite coproducts lie in the stable class and the invariant of their sum is the sum of the invariants. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
variable {ι : Type} {X : ι → D} {I : Finset ι} {s : ∀ i, X i ⟶ A} {t : ∀ i, X i ⟶ B}
open ZeroObject
variable (u : AdditiveInvariant P w)
include u

theorem AdditiveInvariant.biprod (l : P A) (r : P B) :
    P (A ⊞ B) ∧ w (A ⊞ B) = w A + w B :=
  let e := (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact
  ⟨u.extension _ e l r,u.add e l r⟩

theorem AdditiveInvariant.exists_sum (X : ι → D) (I : Finset ι) (p : ∀ i ∈ I, P (X i)) :
    ∃ (A : D) (s : ∀ i, X i ⟶ A), CoproductOn I s ∧ P A ∧ w A = ∑ i ∈ I, w (X i) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => 0,⟨?_,?_⟩,u.zero (isZero_zero _),?_⟩
    · exact fun _ => ⟨0,by simp⟩
    · exact fun _ _ _ => (isZero_zero _).eq_of_src _ _
    · rw [u.vanishes (isZero_zero _),Finset.sum_empty]
  | @insert x I e ih =>
    obtain ⟨A,s,l,h,d⟩ := ih (fun i g => p i (Finset.mem_insert_of_mem g))
    obtain ⟨t,k⟩ := l.insert x e
    obtain ⟨v,w⟩ := u.biprod (p x (Finset.mem_insert_self _ _)) h
    exact ⟨_,t,k,v,by rw [w,d,Finset.sum_insert e]⟩

theorem AdditiveInvariant.sum (l : CoproductOn I s) (p : ∀ i ∈ I, P (X i)) :
    P A ∧ w A = ∑ i ∈ I, w (X i) := by
  obtain ⟨B,t,r,g,h⟩ := u.exists_sum X I p
  obtain ⟨e⟩ := l.unique r
  exact ⟨u.of_iso e g,(u.iso e).trans h⟩
end Oka.Grauert.Hyper.Numeric
