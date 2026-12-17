import ANNS.ChapterIII.SeveralVariables

open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace Filter Set
open scoped Topology

noncomputable section

variable {n m : ℕ} {D : Set (H n)} {f : H n → ℂ}

example (h : AnalyticOnNhd ℂ f (Polydisc.closedBox 0 (fun _ ↦ 1))) (a : Fin n → ℕ) :
    ‖Polydisc.multiD a f 0‖ ≤ (∏ j, ((a j).factorial:ℝ)) *
      ⨆ z : ↥(Polydisc.closedBox (0 : H n) (fun _ ↦ 1)), ‖f z.val‖ := by
  simpa using Polydisc.formula_120 h (fun _ ↦ zero_lt_one) a

example (f : H 0 → ℂ) (a : Fin 0 → ℕ) (x : H 0) : Polydisc.multiD a f x = f x := rfl

example {u : ℕ → H n → ℂ} (ho : IsOpen D) (hu : ∀ j, DifferentiableOn ℂ (u j) D)
    (hb : ∀ K, K ⊆ D → IsCompact K → ∃ M : ℝ, ∀ j, ∀ x ∈ K, ‖u j x‖ ≤ M) :
    ∃ (g : H n → ℂ) (s : ℕ → ℕ), StrictMono s ∧ AnalyticOnNhd ℂ g D ∧
      ∀ a, TendstoLocallyUniformlyOn (fun j ↦ Polydisc.multiD a (u (s j)))
        (Polydisc.multiD a g) atTop D := by
  obtain ⟨g,s,hs,hg,_,h⟩ := Holomorphic.montel_sequence ho hu hb
  exact ⟨g,s,hs,hg,h⟩

example (V : Opens (H n)) : CompleteSpace (Holomorphic.AlgebraOn V) :=
  (Holomorphic.frechet V).1

example (V : Opens (H n)) :
    let K := SmoothFunctions.openCompactCover V.isOpen
    let h := SmoothFunctions.openCompactCover_locally V.isOpen
    LinearMap.ker (Holomorphic.dbar K h).toLinearMap ≃L[ℂ] Holomorphic.AlgebraOn V :=
  Holomorphic.kerDbarEquiv _ (SmoothFunctions.openCompactCover_locally V.isOpen)

example {v : H n → H n} {z : H n} (ho : IsOpen D) (hv : DifferentiableOn ℂ v D)
    (hz : z ∈ D) : ∃ ε W φ, z ∈ W ∧ LocalFlows.IsLocalFlow v D W ε φ ∧
      ∀ t ∈ Ioo (-ε) ε, AnalyticOnNhd ℂ (φ t) W := by
  obtain ⟨ε,W,φ,hw,h,_,_,_,ha,_⟩ := Flow.formula_123 ho hv hz
  exact ⟨ε,W,φ,hw,h,ha⟩

example {D : Set (H n × H m)} {P : H n × H m → H m} {a : H n} {b : H m}
    (ho : IsOpen D) (hf : DifferentiableOn ℂ P D) (hp : (a,b) ∈ D)
    (h0 : P (a,b) = 0) (hd : (Jacobian.hol (fun w ↦ P (a,w)) b).det ≠ 0) :
    ∃ U V g, Implicit.Graph P D a b U V g :=
  Implicit.implicit_theorem ho hf hp h0 hd

example {V : Set (H m)} {F : H n → H m} {G : H m → H n}
    (h : Biholomorphic F G D V) (hn : D.Nonempty) : n = m := h.dimension hn

example {V : Set (H n)} {F G : H n → H n} {x : H n}
    (h : Biholomorphic F G D V) (hx : x ∈ D) :
    0 < LinearMap.det (fderiv ℝ F x).toLinearMap :=
  Jacobian.positive_det (h.forward x hx).differentiableAt (h.det_ne hx)

example {U : Opens (H n)} {V : Opens (H m)} {F : H n → H m} {G : H m → H n}
    (h : Biholomorphic F G U V) :
    Holomorphic.AlgebraOn V ≃A[ℂ] Holomorphic.AlgebraOn U := h.pullEquiv
