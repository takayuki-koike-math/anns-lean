import ANNS.ChapterIII.SamuelTaylorApprox

section Example0
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable {J : Ideal B} {M N : Submodule B (Multiset ι → B)} {g : Multiset ι → B}

example (e : ∀ d, M ≤ N ⊔ J • M ⊔ errorSpace J d) : M ≤ approx J N :=
  all_approx e

example (h : g ∈ approx J M) (k : ℕ) : ∃ y ∈ M, Weight J k (g-y) :=
  approx_get h k

example (h : g ∈ approx J M) (t : Multiset ι)
    (p : ∀ y ∈ M, push t y ∈ N) : push t g ∈ approx J N :=
  push_approx h t p

example (h : g ∈ approx J M) (s : Multiset ι)
    (q : ∀ y ∈ M, y s ∈ J ^ n) : g s ∈ J ^ n := single_approx h q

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
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (w : Samuel.Axes α ι)


variable {I : Ideal A} {M : Submodule A (Multiset ι → A)} (o : MonomialOrder ι)

example {a : A} (h : a ∈ I) (t : Multiset ι) :
    w.series (w.monomial t*a) - push t (w.series a) ∈ maximalIdeal A • w.source I :=
  w.series_times h t

example (e : errorSpace (maximalIdeal A) k ≤ M)
    (p : ∀ s ∈ w.diagram o I, ∃ y ∈ I, w.Leading o s y ∧ w.series y ∈ M) :
    w.source I ≤ M := w.source_le_of_heads o e p

example (p : ∀ s ∈ w.diagram o I, ∃ (t u : Multiset ι) (a : A),
      a ∈ I ∧ w.Leading o t a ∧ s = t+u ∧
      push u (w.series a) ∈ M ⊔ maximalIdeal A • w.source I) :
    w.source I ≤ approx (maximalIdeal A) M := w.source_approx_shifts o p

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
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (w : Samuel.Axes α ι)


open scoped Pointwise
variable (o : MonomialOrder ι) {x y : A} {s t : Multiset ι}

example (p : w.Leading o s x) (q : w.Leading o t y) :
    w.Leading o (s+t) (x*y) := w.leading_mul p q

example (p : w.Leading o s x) (e : x*y ∈ maximalIdeal A ^ (s.card+n)) :
    y ∈ maximalIdeal A ^ n := w.cancel_order p e

include w o in
example (M : Submodule A (Multiset ι → A)) (g : Multiset ι → A)
    (e : x ≠ 0) (h : x • g ∈ approx (maximalIdeal A) (x • M)) :
    g ∈ approx (maximalIdeal A) M := w.cancel_approx o e h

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


variable {I : Ideal A} (o : MonomialOrder ι)

example (e : Window ι (profile α I) k) : SmallSlots (w.diagram o I) k :=
  w.slots o e

example (e : Window ι (profile α I) k) : ∃ Z, PivotData w I o k Z :=
  w.pivot_data o e

example {Z : Positions (w.diagram o I) k → A} (v : PivotData w I o k Z)
    (a : A) (ha : a ∈ I) (d : ℕ) :
    ∃ y ∈ shiftSpan (w.normalized slot Z) (chosen slot k),
      Weight (maximalIdeal A) d (w.series a - y) :=
  approx_get (v.source (w.series_mem ha)) d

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
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (w : Samuel.Axes α ι)


example (s t : Multiset ι) (g : Multiset ι → B) : push (s+t) g = push s (push t g) :=
  push_add s t g

example (β : ℂ →+* B) (s t : Multiset ι) :
    ∃ c : B, IsUnit c ∧ ∀ g : Multiset ι → B, push t g (s+t) = c * g s :=
  push_hit β s t

example (t : Multiset ι) (J : Ideal B) (g : Multiset ι → B) (e : Weight J k g) :
    Weight J (k+t.card) (push t g) := e.shift_by t

example (i : ι) (a : A) : pushVar i (w.series a) =
    w.series (w.coord i*a) - w.coord i • w.series a := w.push_series i a

end
end Example4
