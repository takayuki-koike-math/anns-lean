module

public import Oka.FibreTensorPresentation

/-! A finite presentation with the tensor comparison already known on its source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct

variable {D : Action R F q} {u : E → (F ⟶ G)} {I : Ideal R} {a : F ⟶ L}

theorem length_pi (n : ℕ) (j : IsFiniteLength R (R ⧸ I)) :
    IsFiniteLength R (Fin n → R ⧸ I) := by
  obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp j
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩

theorem cover (r : Reduction D I a) (s : QuotientAt D.coh I a)
    (j : IsFiniteLength R (R ⧸ I)) (t : ∀ z ∈ I, ∀ y : E, z • y = 0)
    (k : IsFiniteLength R E) (h : Stalks D u) :
    ∃ (n : ℕ) (l : (Fin n → R ⧸ I) →ₗ[R] E) (b : copies L n ⟶ G)
        (w : (Fin n → R ⧸ I) → (F ⟶ copies L n)),
      Function.Surjective l ∧ IsFiniteLength R l.ker ∧
      Stalks D w ∧ Realizes D.coh w ∧ ∀ y, w y ≫ b = u (l y) := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp k).1
  obtain ⟨n,v,hv⟩ := finite_presentation I t
  obtain ⟨b,hb⟩ := presentation r t h v
  exact ⟨n,combine I t v,b,columns n (cyclic I a D),hv,
    (length_pi n j).of_injective (combine I t v).ker.subtype_injective,
    columns_stalks n (cyclic_stalks I a r),columns_coh n (D := D) (cyclic_coh I a s),hb⟩
end Oka.Grauert.FibreTensor
