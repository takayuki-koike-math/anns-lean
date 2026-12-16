module

public import ANNS.ChapterII.FlatSequenceTransfer
public import ANNS.ChapterI.NonnegativeCohomologyRepresentatives

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Every lift of a closed element gives a unique closed preimage of its differential. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open NonnegativeCohomology
variable {R S T : ℕ → Type} [∀ n, AddCommGroup (R n)] [∀ n, Module ℂ (R n)]
    [∀ n, AddCommGroup (S n)] [∀ n, Module ℂ (S n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Module ℂ (T n)]
    (α : ∀ n, R n →ₗ[ℂ] R (n+1)) (β : ∀ n, S n →ₗ[ℂ] S (n+1))
    (γ : ∀ n, T n →ₗ[ℂ] T (n+1)) (hβ : ∀ n b, β (n+1) (β n b) = 0)
    (f : ∀ n, R n →ₗ[ℂ] S n) (g : ∀ n, S n →ₗ[ℂ] T n)
    (hf : ∀ n a, f (n+1) (α n a) = β n (f n a))
    (hg : ∀ n b, g (n+1) (β n b) = γ n (g n b)) (h : ∀ n, Short (f n) (g n))


include hf hg hβ h in
theorem lift_closed (q : ℕ) (w : cycles γ q) (b : S q) (hb : g q b = w.val) :
    ∃! u : cycles α (q+1), f (q+1) u.val = β q b := by
  have he : g (q+1) (β q b) = 0 := by rw [hg,hb]; exact w.property
  obtain ⟨u,hu⟩ := ((h (q+1)).2.1 _).mp he
  have hz : α (q+1) u = 0 := by
    apply (h (q+2)).1
    rw [hf,hu,hβ,map_zero]
  exact ⟨⟨u,hz⟩,hu,fun v hv ↦ Subtype.ext ((h (q+1)).1 (hv.trans hu.symm))⟩

end ANNS.ChapterII.LocalDeRham.LinearPull
