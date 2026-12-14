import ANNS

open Set MeasureTheory
open scoped ContDiff NNReal

-- Access the source-numbered elementary calculus results after `import ANNS`.
example : ¬ ContinuousAt ANNS.BasicCalculus.separatelySmooth (0, 0) :=
  ANNS.ChapterI.mini_exercise_4_1.2.2

example : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
  (ANNS.ChapterI.lemma_4_2 (by norm_num)).mpr (by norm_num)

-- The implicit function API supplies open product neighborhoods and C1 regularity.
example {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (hab : (a, b) ∈ U)
    (hzero : F (a, b) = 0) (hpartial : deriv (fun y => F (a, y)) b ≠ 0) :
    ∃ (I J : Set ℝ) (f : ℝ → ℝ),
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧ I ×ˢ J ⊆ U ∧
      ContDiffOn ℝ 1 f I ∧ MapsTo f I J ∧ f a = b ∧
      ∀ x ∈ I, ∀ y ∈ J, F (x, y) = 0 ↔ y = f x :=
  ANNS.ChapterI.mini_exercise_4_5 hU hF hab hzero hpartial

-- ANNS strict convexity is the local C2-perturbation notion.
example (x : ℝ) : ANNS.Convexity.StrictlyConvexAt (fun y : ℝ => ‖y‖ ^ 2) x := by
  apply ANNS.Convexity.strictlyConvexAt_of_positive_hessian (contDiff_norm_sq ℝ).contDiffAt
  intro v hv
  rw [ANNS.Convexity.hessian_norm_sq_apply]
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv))

-- The normalized bump gives a concrete smooth maximum, with no kernel-existence assumption.
example : Monotone
    (ANNS.RegularizedMax.standardProfile.toKernel (by norm_num : (0 : ℝ) < 1 / 4)).regularized :=
  (ANNS.ChapterI.example_4_9 ANNS.RegularizedMax.standardProfile (by norm_num)).2.1

example (x : Fin 2 → ℝ) :
    ANNS.Convexity.StrictlyConvexAt (fun y : Fin 2 → ℝ => Real.log (1 + ∑ i, Real.exp (y i))) x :=
  ANNS.ChapterI.mini_exercise_4_10_ii x

-- A smooth strictly increasing and strictly convex function exceeding all positive factorials.
example : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ n : ℕ, 0 < n → (n.factorial : ℝ) < θ n) ∧
    (∀ x : ℝ, 0 < deriv θ x) ∧ (∀ x : ℝ, 0 < deriv (deriv θ) x) :=
  ANNS.ChapterI.mini_exercise_4_11_i (fun n => (n.factorial : ℝ))

-- Chapter-end Exercise I.4 can be cited independently of the analytic construction above.
example : volume (ANNS.DiophantineMeasure.Dio 2)ᶜ = 0 :=
  ANNS.ChapterI.exercise_4_ii (by norm_num)

-- The source's complete curve space uses the uniform metric automatically.
example : CompleteSpace (ANNS.ODE.CurveSpace 0 1 (0 : ℝ) 1 1) :=
  ANNS.ChapterI.miniExercise_4_13 0 1 0 1 1

example {f : ℝ → ℝ → ℝ} {α β a b L M : ℝ} (d : ANNS.ODE.Data f α β a b L M) :
    ContractingWith (1 / 2 : ℝ≥0) d.picard := ANNS.ChapterI.miniExercise_4_14 d

-- The regular-singular solution is continuous at the singular endpoint without an input.
example {a r : ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hF : ContinuousOn F (Ico 0 r)) :
    ContinuousOn (ANNS.RegularSingularODE.H a F) (Ico 0 r) :=
  (ANNS.ChapterI.miniExercise_4_15_exists ha hF).1

-- Rotation is smooth by its explicit formula; general ODE regularity is not needed.
example : ANNS.RotationFlow.flow (Real.pi / 2) (1, 0) = (0, 1) := by
  simp [ANNS.RotationFlow.flow]

-- The general local-flow theorem now proves joint regularity internally.
example
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {v : (ℝ × ℝ) → ℝ × ℝ}
    (hv : ContDiffOn ℝ 1 v U) {p : ℝ × ℝ} (hp : p ∈ U) :
    ∃ ε V φ, p ∈ V ∧ ANNS.LocalFlows.IsLocalFlow v U V ε φ := by
  obtain ⟨ε, V, φ, hV, hφ, _⟩ := ANNS.ChapterI.theorem_4_17 hU hv hp
  exact ⟨ε, V, φ, hV, hφ⟩

-- Joint continuity on the whole domain now needs no FlowRegularity argument.
example {U V : Set (ℝ × ℝ)} {ε : ℝ} {v : (ℝ × ℝ) → ℝ × ℝ}
    {φ : ℝ → (ℝ × ℝ) → ℝ × ℝ} (hφ : ANNS.LocalFlows.IsTimeFlow v U V ε φ)
    (hv : ContDiffOn ℝ 1 v U) : ContinuousOn (Function.uncurry φ) (Ioo (-ε) ε ×ˢ V) :=
  hφ.continuousOn hv

-- The same is true of time regularity, with the usual one extra derivative.
example {U V : Set (ℝ × ℝ)} {ε : ℝ} {v : (ℝ × ℝ) → ℝ × ℝ}
    {φ : ℝ → (ℝ × ℝ) → ℝ × ℝ} (hφ : ANNS.LocalFlows.IsTimeFlow v U V ε φ)
    (hv : ContDiffOn ℝ 2 v U) {x : ℝ × ℝ} (hx : x ∈ V) :
    ContDiffOn ℝ 3 (fun t ↦ φ t x) (Ioo (-ε) ε) := hφ.contDiffOn_time 2 hv hx

private theorem affineContract (p : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2 + p ^ 2) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  have he : x / 2 + p ^ 2 - (y / 2 + p ^ 2) = (x - y) / 2 := by ring
  rw [he, abs_div]
  norm_num
  exact le_of_eq (by ring)

-- Smooth dependence of actual Banach fixed points, for a nonlinear parameter family.
noncomputable example : ContDiff ℝ ∞
    (fun p : ℝ ↦ ContractingWith.fixedPoint (fun x : ℝ ↦ x / 2 + p ^ 2) (affineContract p)) := by
  apply ANNS.FixedPoint.contDiff_fixedPoint (by simp) _ affineContract
  fun_prop

-- Every actual time flow of a local Ck field has joint Ck regularity.
example {k : ℕ} (hk : 0 < k) {U V : Set (ℝ × ℝ)} {ε : ℝ}
    {v : (ℝ × ℝ) → (ℝ × ℝ)} {φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hv : ContDiffOn ℝ k v U) (hφ : ANNS.LocalFlows.IsTimeFlow v U V ε φ) :
    ContDiffOn ℝ k (Function.uncurry φ) (Set.Ioo (-ε) ε ×ˢ V) :=
  hφ.contDiffOn hk hv
