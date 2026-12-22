module

public import ANNSUedaBridge.FormalIVApproximation

/-! # ANNS IV.2.14. Flatness from approximable finite relations -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R S : Type*} [CommRing R] [CommRing S]

theorem flat_of_approx [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (J : Ideal S) [IsAdicComplete J S]
    (h : ∀ {l : ℕ} (a : Fin l → R) (x : Fin l → S),
      row (f ∘ a) x = 0 → ∀ n : ℕ,
      ∃ z, Generated f a z ∧ x - z ∈ J ^ n • (⊤ : Submodule S (Fin l → S))) :
    f.Flat := by
  apply flat_of_generates
  intro l a x hx
  obtain ⟨k,v,hv⟩ := finite_columns a
  apply generated_of_mem (v := v) _ hv.le
  apply closed J
  intro n
  obtain ⟨z,hz,he⟩ := h a x hx n
  exact ⟨z,generated_mem hz hv.ge,he⟩

end ANNS.ChapterIV.SteinLimit
