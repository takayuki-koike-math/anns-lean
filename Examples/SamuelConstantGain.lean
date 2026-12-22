import ANNS.ChapterIII.SamuelConstantGain

section Example0
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (w : Samuel.Axes α ι)


variable [IsLocalRing B] {I : Ideal A} {J : Ideal B} {ε : B} {f : A →+* B}
    {o : MonomialOrder ι}
    {Z : Positions (w.diagram o I) k → A}
    {G : Positions (w.diagram o I) k → Multiset ι → B}
    (h : Dilated w β f I J ε o k Z G)

example (a₁ : Passage α β f I J ε) (u : ¬ IsUnit ε) (v : Window ι (profile α I) k)
    (q : Threshold w I (profile α I) k f ε (maximalIdeal B)) :
    ∃ Z G, Dilated w β f I J ε o k Z G := a₁.dilated u v q o

include h

example (a : A) (e : a ∈ I) : scaled w f ε a ∈ approx (maximalIdeal B) (pool G) :=
  h.scaled_mem e

example (j : Positions (w.diagram o I) k) (t : Multiset ι) :
    HeadAt o (slot j + t) (push t (G j)) := h.head_shift j t

example (v : profile α I 1 = 0) (j : Positions (w.diagram o I) k) :
    G j 0 ∈ maximalIdeal B ^ 2 :=
  ((h.weight j).mono (h.order_two v j)).constant

end
end Example0

section Example1
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [IsLocalRing B] {σ : Type} [Fintype σ] {o : MonomialOrder ι}
    {p : σ → Multiset ι} {G : σ → Multiset ι → B} (a₀ : Prepared o p G k)
    {g : Multiset ι → B} {s t u v : Multiset ι} {i j : σ}
include a₀

example (e : p i+t = s) (h : g ∈ maximalIdeal B^n • fromRow o p G s) :
    ∃ b : B, g - b • push t (G i) ∈ level G n (later o p G s) :=
  a₀.split e h

example (e : g ∈ level G n (later o p G s)) : g s ∈ maximalIdeal B ^ (n+1) :=
  a₀.level_row e

example (h : g ∈ level G n (fromRow o p G s)) (u : g s ∈ maximalIdeal B ^ (n+1)) :
    g ∈ level G n (later o p G s) := a₀.advance h u

end
end Example1

section Example2
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [IsLocalRing B] {σ : Type} [Fintype σ] {o : MonomialOrder ι}
    {p : σ → Multiset ι} {G : σ → Multiset ι → B} (a₀ : Prepared o p G k)
    {s t u v : Multiset ι} {i j : σ}
include a₀

example (b₁ : p i + t = s) (b₂ : p j + u = s) (a : p i ≤ v) (b : p j ≤ v)
    (c : v ≤ s) (q : v.card ≤ k) :
    ReducesTo o p G s (push t (G i)) (push u (G j)) :=
  a₀.common b₁ b₂ a b c q

example (b₁ : p i + t = s) (b₂ : p j + u = s) :
    ∃ c : B, push t (G i) - c • push u (G j) ∈ reductions o p G s :=
  a₀.pair b₁ b₂

example (b₁ : p i + t = s) (b₂ : p j + u = s) :
    ReducesTo o p G (s+v) (push (t+v) (G i)) (push (u+v) (G j)) := by
  rw [push_right t v,push_right u v]
  exact (a₀.pair b₁ b₂).push_by v

end
end Example2

section Example3
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (w : Samuel.Axes α ι)


variable [IsLocalRing B] {I : Ideal A} {J : Ideal B} {ε : B} {f : A →+* B}
    {o : MonomialOrder ι}
    {Z : Positions (w.diagram o I) k → A}
    {G : Positions (w.diagram o I) k → Multiset ι → B}
    (h : Dilated w β f I J ε o k Z G)

variable [IsNoetherianRing B] (W : Samuel.Axes β ι)
include h W

example : Prepared o slot G k := h.prepared W

example (i : Positions (w.diagram o I) k) (t : Multiset ι) (l : (slot i).card+t.card ≤ k) :
    remainder slot G (push t (G i)) ∈ approx (maximalIdeal B) (maximalIdeal B • pool G) :=
  h.low_relation W i t l

example (i : Positions (w.diagram o I) k) (t : Multiset ι) (l : (slot i).card+t.card ≤ k)
    (n : ℕ) : ∃ y ∈ maximalIdeal B • pool G, Weight (maximalIdeal B) n
      (remainder slot G (push t (G i)) - y) :=
  approx_get (h.low_relation W i t l) n

end
end Example3

section Example4
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [IsLocalRing B] {σ : Type} [Fintype σ] {o : MonomialOrder ι}
    {p : σ → Multiset ι} {G : σ → Multiset ι → B} (a₀ : Prepared o p G k)
    {g : Multiset ι → B} {s t u v : Multiset ι} {i j : σ}
include a₀

variable [Fintype ι] {d : ℕ}

example (h : g ∈ approx (maximalIdeal B) (maximalIdeal B ^ n • pool G))
    (e : ∀ t : Multiset ι, t.card ≤ d → g t ∈ maximalIdeal B ^ (n+1)) :
    g ∈ maximalIdeal B ^ (n+1) • pool G ⊔ errorSpace (maximalIdeal B) d := a₀.sweep h e

example (h : g ∈ approx (maximalIdeal B) (pool G))
    (e : ∀ t : Multiset ι, t.card ≤ d+n*n → g t ∈ maximalIdeal B ^ n) :
    g ∈ maximalIdeal B ^ n • pool G ⊔ errorSpace (maximalIdeal B) d :=
  a₀.raise_coefficients h n d e

example (b : ∀ i, 2 ≤ (p i).card) (h : g ∈ approx (maximalIdeal B) (pool G))
    (e : ∀ t : Multiset ι, t.card ≤ n+2+n*n → g t ∈ maximalIdeal B ^ n) :
    g 0 ∈ maximalIdeal B ^ (n+2) := a₀.gain b h n e

end
end Example4
