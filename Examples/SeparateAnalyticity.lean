import ANNS.ChapterIII.SeparateAnalyticity

open ANNS.ChapterIII ANNS.ChapterIII.Hartogs ANNS.ChapterIII.CauchyRiemann
open ANNS.ChapterIII.PowerSeries TopologicalSpace Metric
open scoped Classical

variable {n : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

example (hD : IsOpen D) (hf : Separate D f) : UniformSeries D f :=
  (theorem_1_18 hD).1.mp hf

example (hD : IsOpen D) (hf : Separate D f) : ContinuousOn f D :=
  (hf.analytic hD).continuousOn

example (D : Set (Fin 0 → ℂ)) (hD : IsOpen D) (f : (Fin 0 → ℂ) → ℂ) :
    UniformSeries D f :=
  (theorem_1_18 hD).1.mp fun _ _ i ↦ Fin.elim0 i

example (hD : IsOpen D) (hf : WeakSolution (coords n ⁻¹' D) (f ∘ coords n)) :
    ∃ g, Separate D g ∧ aeOn D g f ∧ ∀ h, Separate D h → aeOn D h f → Set.EqOn h g D :=
  (ANNS.ChapterIII.remark_1_19 hD).mp hf

example (hD : IsOpen D) (hc : ContinuousOn f D)
    (hf : WeakSolution (coords n ⁻¹' D) (f ∘ coords n)) : Separate D f :=
  (theorem_1_18_continuous hD hc).mpr hf

example {U : Set ℂ} (hU : IsOpen U) {r M : ℝ} (hr : 0 < r) (g : ℂ → ℂ → ℂ)
    (hx : ∀ w ∈ ball (0:ℂ) r, DifferentiableOn ℂ (fun z ↦ g z w) U)
    (hy : ∀ z ∈ U, DifferentiableOn ℂ (g z) (ball 0 r))
    (hb : ∀ z ∈ U, ∀ w ∈ ball (0:ℂ) r, ‖g z w‖ ≤ M) (k : ℕ) :
    DifferentiableOn ℂ (fun z ↦ coeff (g z) k) U :=
  mini_exercise_1_21 hU hr hx hy hb k

example (Ω : Opens (Fin n → ℂ)) {q : ℕ} (F : Fin q → (Fin n → ℂ) → ℂ)
    (hF : ∀ i, Separate (Ω : Set _) (F i)) (p : Ω) :
    Holomorphic.RelationFamily (D := Ω) F (fun i ↦ (hF i).analytic Ω.isOpen) p :=
  theorem_1_41_separate Ω F hF p
