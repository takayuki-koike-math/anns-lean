import ANNSUedaBridge.FrameReturn
import ANNSUedaBridge.QuadraticSuspension

open Set ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV

-- The same multiplier detects a trivial normal power and a tangent-to-identity return.
example (S : Data) (hu : ‖S.μ‖ = 1) {q : ℕ} (hq : 0 < q)
    (hp : NormalPower S.smooth S.compact q) (m : ℕ) :
    FiniteType S.center m ↔
      analyticOrderAt (fun z => (S.f : ℂ → ℂ)^[q] z - z) (0 : ℂ) = ↑(m+1) :=
  S.exact_iff_return hq ((S.power_iff hu q).mp hp) m

-- At positive type n+1 the obstruction at jet level n has one nonzero value.
example (S : Data) {q : ℕ} (hq : 0 < q) (hm : S.μ^q = 1) (n : ℕ) :
    FiniteType S.center (n+1) ↔
      ∃ u, u ≠ 0 ∧ (S.scaled.ueda S.thin).obstructions S.scaled.covers n = {u} :=
  (S.exact_iff_return hq hm (n+1)).trans (S.return_obstruction hq hm n)

-- The germ -w + b*w^2 gives a type-two curve and a normalized potential.
example {a b : ℂ} (ha : 1 < ‖a‖) (hb : b ≠ 0) :
    ∃ S : Data, Marked S a (ANNS.ChapterIV.Suspension.quadratic b) ∧ FiniteType S.center 2 ∧
      exponent S.smooth S.compact = 2 ∧ S.returnOrder 2 = ↑(3 : ℕ) ∧
      ∃ (V : Set S.Surface) (φ : S.Surface → ℝ), IsOpen V ∧ S.center ⊆ V ∧
        Strong (V \ S.center) φ ∧ NormalizedAt S.center 2 φ := by
  obtain ⟨S,h,r,_,_,e,k⟩ := suspension_309_quadratic ha hb
  exact ⟨S,h,r.finite,k,e,r.normalized⟩
