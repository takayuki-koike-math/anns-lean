module

public import Oka.HyperInvariantEuler

/-! Coproducts indexed by a finite subset, useful when the remaining summands in a total complex vanish. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 134000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
variable {ι : Type} {X : ι → D} {I : Finset ι} {s : ∀ i, X i ⟶ A} {t : ∀ i, X i ⟶ B}
open ZeroObject

structure CoproductOn {X : ι → D} (I : Finset ι) {A : D} (s : ∀ i, X i ⟶ A) : Prop where
  desc : ∀ {Z : D} (f : ∀ i, X i ⟶ Z), ∃ g : A ⟶ Z, ∀ i ∈ I, s i ≫ g = f i
  ext : ∀ {Z : D} (f g : A ⟶ Z), (∀ i ∈ I, s i ≫ f = s i ≫ g) → f = g

omit [Abelian D] in
theorem CoproductOn.unique (l : CoproductOn I s) (r : CoproductOn I t) : Nonempty (A ≅ B) := by
  obtain ⟨f,hf⟩ := l.desc t
  obtain ⟨g,hg⟩ := r.desc s
  exact ⟨⟨f,g,l.ext _ _ (fun i h => by rw [← assoc,hf i h,hg i h,comp_id]),
    r.ext _ _ (fun i h => by rw [← assoc,hg i h,hf i h,comp_id])⟩⟩

theorem CoproductOn.insert (h : CoproductOn I s) (x : ι) (e : x ∉ I) :
    ∃ t : ∀ i, X i ⟶ X x ⊞ A, CoproductOn (insert x I) t := by
  let t (i : ι) : X i ⟶ X x ⊞ A :=
    if p : i = x then eqToHom (congrArg X p) ≫ biprod.inl else s i ≫ biprod.inr
  have a : t x = biprod.inl := by simp [t]
  have b (i : ι) (hi : i ∈ I) : t i = s i ≫ biprod.inr :=
    dite_eq_right (show i ≠ x from fun u => e (u ▸ hi))
  refine ⟨t,?_,?_⟩
  · intro Z f
    obtain ⟨g,hg⟩ := h.desc f
    refine ⟨biprod.desc (f x) g,?_⟩
    intro i vi
    rcases Finset.mem_insert.mp vi with rfl|v
    · rw [a,biprod.inl_desc]
    · rw [b i v,assoc,biprod.inr_desc,hg i v]
  · intro Z f g p
    apply biprod.hom_ext'
    · simpa only [a] using p x (Finset.mem_insert_self _ _)
    · apply h.ext
      intro i hi
      simpa only [b i hi,assoc] using p i (Finset.mem_insert_of_mem hi)
end Oka.Grauert.Hyper.Numeric
