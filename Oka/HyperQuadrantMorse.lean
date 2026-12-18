module

public import Oka.HyperNaturalDiagonal
public import Oka.HyperSpectralMorse

/-! First-quadrant specialization with prescribed dimensions on the second page and at the limit. -/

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
variable (E : E₂CohomologicalSpectralSequence D) (V : ℕ → ℕ → ℕ) (h : ℕ → ℕ)

theorem quadrant_finite (l : Region E 0)
    (t : ∀ i j : ℕ, FiniteAt F ((E.page 2 le_rfl).X (i,j))) (x : ℤ × ℤ) :
    FiniteAt F ((E.page 2 le_rfl).X x) := by
  obtain ⟨i,j⟩ := x
  by_cases v : i < 0 ∨ j < 0
  · exact (stable F).zero (l _ _ v)
  obtain ⟨i,rfl⟩ : ∃ q : ℕ, i = q := ⟨i.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ q : ℕ, j = q := ⟨j.toNat,by omega⟩
  exact t i j

omit [F.PreservesZeroMorphisms] [F.PreservesHomology] in
theorem quadrant_diagonal (b : ∀ i j : ℕ, size F ((E.page 2 le_rfl).X (i,j)) = V j i)
    (n : ℕ) : diagonal F E 0 n 2 le_rfl = natSum V n := by
  unfold diagonal
  rw [natInterval]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show (n : ℤ) - j = ((n-j : ℕ) : ℤ) by omega]
  exact b _ _

theorem quadrant_morse (l : Region E 0)
    (t : ∀ i j : ℕ, FiniteAt F ((E.page 2 le_rfl).X (i,j)))
    (b : ∀ i j : ℕ, size F ((E.page 2 le_rfl).X (i,j)) = V j i)
    (g : ∀ n : ℕ, ∃ A : D, Nonempty (Convergence E 0 n A) ∧ size F A = h n) :
    NaturalMorse (natSum V) h := by
  refine spectral_morse F E _ _ _ l (quadrant_finite F E l t) ?_ ?_
  · intro n e
    obtain ⟨n,rfl⟩ : ∃ i : ℕ, n = i := ⟨n.toNat,by omega⟩
    simpa only [Int.toNat_natCast] using quadrant_diagonal F E V b n
  · intro n e
    obtain ⟨n,rfl⟩ : ∃ i : ℕ, n = i := ⟨n.toNat,by omega⟩
    simpa only [Int.toNat_natCast] using g n
end Oka.Grauert.Hyper.Numeric
