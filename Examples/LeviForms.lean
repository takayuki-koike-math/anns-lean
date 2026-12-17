import ANNS.ChapterIII.LeviForms

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hypersurface ANNS.ChapterIII.Defining
open Filter Set Matrix Complex VectorField
open scoped Topology ContDiff Asymptotics

variable {n : ℕ} {M : Set (H n)} {x : H n} {ρ σ : H n → ℝ}

example {f : H n → ℂ} (hf : ContDiffAt ℝ 2 f x)
    (h : ∀ u v, Cartesian.ddc f x u v = 0) : Levi.annsLaplacian f x = 0 :=
  Levi.ddc_harmonic hf h

example (hρ : Defines M 2 ρ x) (hσ : Defines M 2 σ x) :
    ∃ a : H n → ℝ, Near 1 a x ∧ ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ σ y = a y * ρ y :=
  mini_exercise_1_12_i hρ hσ

example (hρ : Defines M 2 ρ x) (hσ : Defines M 2 σ x) (h : FlatAt ρ x) :
    FlatAt σ x := (remark_1_13 hρ hσ).1.mpr h

example {m : ℕ} (hρ : Defines M 2 ρ x) (hσ : Defines M 2 σ x)
    (hside : ∀ᶠ y in 𝓝 x, ρ y < 0 ↔ σ y < 0) {U V : Rect n m}
    (hu : Frame (tangent ρ x) U) (hv : Frame (tangent σ x) V) :
    inertia (gram σ x V.col) = inertia (gram ρ x U.col) :=
  oriented_inertia hρ hσ hside hu hv

example {S : Set (H (n+1))} {p : H (n+1)} {f : H (n+1) → ℝ}
    (hf : Defines S 2 f p) (r : Fin n → ℝ) (hr : IsEigenlist f p r) :
    ∃ U τ b Φ R, NormalForm S f p r U τ b Φ R :=
  lemma_1_14 hf hr

example {S : Set (H 2)} {p : H 2} {f : H 2 → ℝ}
    (hf : Defines S 2 f p) (h₃ : ContDiffAt ℝ 3 f p) :
    ∃ (Φ : OpenPartialHomeomorph (H 2) (H 2)) (c : ℝ) (R : Base 1 → ℝ),
      0 ∈ Φ.source ∧ Φ 0 = p ∧ AnalyticOnNhd ℂ Φ.symm Φ.target ∧
      (∀ᶠ w in 𝓝 0, Φ w ∈ S ↔ (w 1).im = c * ‖w 0‖ ^ 2 + R (base 1 w)) ∧
      R =O[𝓝 0] fun u ↦ sizeSq u ^ (3/2:ℝ) := by
  obtain ⟨r,_,_,_,_,Φ,R,h⟩ := lemma_1_14_exists (m := 1) hf
  refine ⟨Φ,r 0,R,h.source,h.center,h.inverse,?_,(h.equation.cubic h₃).2⟩
  filter_upwards [h.equation.graph] with w hw
  simpa only [model,Fin.sum_univ_one,show height 1 w = (w 1).im from rfl,
    show (base 1 w).1 0 = w 0 from rfl] using hw

example {S : Set ℂ} {p : ℂ} {f : ℂ → ℝ} (hf : Defines S 2 f p) :
    ∃ (c b : ℂ) (R : ℝ → ℝ), c ≠ 0 ∧ R =o[𝓝 0] (fun t : ℝ ↦ |t| ^ 2) ∧
      ∀ᶠ z in 𝓝 0, p + c*z + b*z^2 ∈ S ↔ z.im = R z.re := by
  obtain ⟨u,τ,b,Φ,R,hu,hτ,he,_,_,_,hg,_,hr,_⟩ := remark_1_15 hf
  refine ⟨τ*u,b,R,mul_ne_zero (ofReal_ne_zero.mpr hτ.ne')
    (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)),hr,?_⟩
  simpa only [he] using hg

example (hρ : Defines M ⊤ ρ x) (h : FlatAt ρ x)
    (U V : H n → H n) (hu : Near ⊤ U x) (hv : Near ⊤ V x)
    (hU : Horizontal M ρ x U) (hV : Horizontal M ρ x V) :
    lieBracket ℝ U V x ∈ tangent ρ x :=
  (mini_exercise_1_16_iv hρ).mp h U V hu hv hU hV

example (hρ : Defines M 2 ρ x) : FlatAt ρ x ↔ InvolutiveAt M 1 ρ x :=
  flat_C2 hρ

example {S : Set (H 1)} (hS : ∀ p ∈ S, ∃ f, Defines S 2 f p) : LeviFlat S := by
  intro p hp
  obtain ⟨f,h⟩ := hS p hp
  exact ⟨f,h,remark_1_17 h⟩
