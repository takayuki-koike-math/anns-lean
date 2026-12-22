import ANNS.ChapterIII.OpenRiemannSurfaces

open ANNS.ChapterIII ComplexGeometry ComplexGeometry.Atlas ComplexGeometry.Tangent
open ComplexGeometry.TranslationCurve ComplexGeometry.TranslationCurve.PlaneCover
open ComplexGeometry.AnalyticGeometry ComplexGeometry.AnalyticGeometry.OpenCurve
open TopologicalSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] {A : Atlas X} (b : A.Pure 1)

include b in
example : Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∨
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo punctured) ∨ MarkedElliptic A ∨
    Hyperbolic A :=
  alternatives b

include b in
example [CompactSpace X] (hg : 1 < CurveIndex.genus A)
    {f : ℂ → X} (hf : line.Regular A f) (z w : ℂ) : f z = f w :=
  (entire_iff b).mp hg _ hf z w

include b in
example [NoncompactSpace X] (L L' : Picard.Classes A.object)
    (h : singular b L = singular b L') : L = L' :=
  (singular b).injective h

include b in
example [NoncompactSpace X] {S : Set X} (hc : IsClosed S) (hd : IsDiscrete S)
    (n : S → ℕ) (a : ∀ i,Fin (n i) → ℂ) :
    ∃ f : X → ℂ,(∀ i,MeromorphicOn (f ∘ (chart b i).symm) (chart b i).target) ∧
      (∀ x ∉ S,A.Good f x) ∧
      ∀ i : S,AnalyticAt ℂ ((f ∘ (chart b i.val).symm) -
        principalPart (chart b i.val i.val) (a i)) (chart b i.val i.val) :=
  mittag_leffler b hc hd n a

example {S : Set ℂ} (hc : IsClosed S) (hd : IsDiscrete S) (n : S → ℕ)
    (hn : ∀ i,0 < n i) :
    ∃ f : ℂ → ℂ,Differentiable ℂ f ∧ (∀ z,f z = 0 ↔ z ∈ S) ∧
      ∀ i : S,analyticOrderAt f i.val = n i :=
  weierstrass hc hd n hn

variable {K : Set ℂ} {f : ℂ → ℂ} {ε : ℝ}

example (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ,∀ z ∈ K,q.eval z ≠ 0 ∧ ‖f z - p.eval z / q.eval z‖ < ε :=
  PlanarRunge.runge_rational hK hf hε

example (hK : IsCompact K) (hc : IsPreconnected Kᶜ) (hf : AnalyticOnNhd ℂ f K)
    (hε : 0 < ε) : ∃ p : Polynomial ℂ,∀ z ∈ K, ‖f z - p.eval z‖ < ε :=
  PlanarRunge.runge_polynomial hK hc hf hε
