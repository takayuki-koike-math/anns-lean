module

public import Oka.HyperMorse
public import Oka.HyperRankIdentity

/-! Morse inequalities for any spectral sequence bounded by a translated first quadrant, with exact realization in finite dimensions. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] [F.PreservesHomology]
variable {A B : D}
variable (E : E₂CohomologicalSpectralSequence D) (a n : ℤ)
variable (v h : ℤ → ℕ)

theorem spectral_morse (l : Region E a) (t : ∀ x, FiniteAt F ((E.page 2 le_rfl).X x))
    (b : ∀ n, a ≤ n → diagonal F E a n 2 le_rfl = v n)
    (g : ∀ n, a ≤ n → ∃ A : D, Nonempty (Convergence E a n A) ∧ size F A = h n) :
    Morse a v h := by
  refine ⟨outgoingSum F E a,fun i e => below F E a i l e.le,fun i e => ?_⟩
  obtain ⟨X,⟨c⟩,r⟩ := g i e
  rw [← b i e,← r]
  exact rank_identity F l t c

theorem sequence_morse (l : Region E a) (t : ∀ x, FiniteAt F ((E.page 2 le_rfl).X x))
    (T : ℤ → D) (c : ∀ n, Convergence E a n (T n)) :
    Morse a (fun n => diagonal F E a n 2 le_rfl) (fun n => size F (T n)) :=
  spectral_morse F E a _ _ l t (fun _ _ => rfl) (fun i _ => ⟨T i,⟨c i⟩,rfl⟩)
end Oka.Grauert.Hyper.Numeric
