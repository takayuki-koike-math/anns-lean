module

public import ANNS.ChapterII.FlatSequenceExactness

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Read short exact sequences in supported section coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

section
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

def Short (f : U → V) (g : V → W) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

theorem transfer_short {S : ShortComplex AddCommGrpCat.{0}} (h : S.ShortExact)
    (f : U → V) (g : V → W) (a : U ≃+ S.X₁) (b : V ≃+ S.X₂) (c : W ≃+ S.X₃)
    (p : ∀ x, S.f (a x) = b (f x)) (q : ∀ y, S.g (b y) = c (g y)) :
    Short f g := by
  have h₁ := (AddCommGrpCat.mono_iff_injective _).mp h.mono_f
  have h₃ := (AddCommGrpCat.epi_iff_surjective _).mp h.epi_g
  refine ⟨?_,(transfer_exact a b c p q).mp
    ((ShortComplex.ab_exact_iff_function_exact _).mp h.exact),?_⟩
  · intro x y he
    apply a.injective
    apply h₁
    rw [p,p,he]
  · intro z
    obtain ⟨y,hy⟩ := h₃ (c z)
    obtain ⟨x,rfl⟩ := b.surjective y
    exact ⟨x,c.injective ((q x).symm.trans hy)⟩
end

open HomologicalComplex
theorem transfer_degree {K : ShortComplex (CochainComplex AddCommGrpCat.{0} ℕ)}
    (h : K.ShortExact) (n : ℕ) {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U → V) (g : V → W) (a : U ≃+ K.X₁.X n) (b : V ≃+ K.X₂.X n) (c : W ≃+ K.X₃.X n)
    (p : ∀ x, K.f.f n (a x) = b (f x)) (q : ∀ y, K.g.f n (b y) = c (g y)) :
    Short f g :=
  transfer_short ((shortExact_iff_degreewise_shortExact _).mp h n) f g a b c p q

end ANNS.ChapterII.LocalDeRham.LinearPull
