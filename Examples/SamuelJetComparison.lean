import ANNS.ChapterIII.SamuelJetComparison

section Example0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} 


open TopologicalSpace Filter
open Resolution.Marked
attribute [local instance] OpenLift.incl_open
variable {J F : DefiningIdeal R} {Z : Set R.space} {d m k : ℕ}

open SurfaceDescent.Curve
variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

open SurfaceDescent
variable {A B : Marked.FiniteIdeal R} {K : Set R.space}

open StrictBlowup.RegularCenter

open AnalyticGeometry.Codimension Crossings
variable {Γ : Comparisons R}


open Reduction Monomial.Separation
variable {D : Marked.FiniteIdeal T} {r : Marked.Route π k}
    {W : Set A.carrierSpace.space}


variable {ρ : S ⟶ T} {l : L ⟶ R} {q : S ⟶ L} {o : L.space} {X : Set T.space}


variable {G : Marked.FiniteIdeal S} {α : S ⟶ R}
  {p : A.carrierSpace ⟶ T} {q' : G.carrierSpace ⟶ L}
  {g : G.carrierSpace ⟶ A.carrierSpace} {β : L ⟶ T}




variable {x₀ : A.carrierSpace.space}


variable {b : Stage π Z}

example (u : TopCover Γ A n K p) (r : Lowering Γ A K) : Lowers T n :=
  r.descend u

example (a : StrongLowering) (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsCompact (singular R)) (t : ∀ x ∈ singular R, EmbeddingAtMost R x (n+1)) :
    Lowers R n := a.lowers h hr k t

example (a : StrongLowering) (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsCompact (singular R)) : FiniteResolution R := a.finite h hr k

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

variable (I : Ideal A) (o : MonomialOrder ι) (H : ℕ → ℕ)

example : (vertices (w.diagram o I)).Finite := finite_vertices _

example : (Samuel.family ι H).Finite := finite_family ι H

example : ∃ b, Samuel.Window ι H b := Samuel.window ι H

include w o in
example (t : Samuel.Window ι H k) (p : ∀ j, j ≤ k → profile α I j = H j) :
    H ≤ profile α I := w.compare o t I p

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

variable (I : Ideal A) (o : MonomialOrder ι)

example : IsUpperSet (w.diagram o I) := w.upper o I

example : profile α I = counts (w.diagram o I) := w.profile_eq o I

example : ∃ a : Positions (w.diagram o I) k → A,
    (∀ s, a s ∈ I) ∧ ∀ s, w.Leading o s.val.val (a s) := by
  obtain ⟨a,h,e⟩ := w.pivots o I k
  exact ⟨a,h,fun s => w.normalized_leads o (h s) (e s)⟩

example (a : A) (ha : a ∈ I)
    (h : ∀ t : Positions (w.diagram o I) k, w.entry t.val.val a = 0) :
    a ∈ maximalIdeal A ^ (k+1) := w.zero_on_pivots o ha h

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

example (s t : Multiset ι) (a : A) : w.op (s+t) a = w.op s (w.op t a) :=
  w.compose s t a

example (a : A) :
    a ∈ maximalIdeal A ^ (k+1) ↔ ∀ s : Multiset ι, s.card ≤ k → w.op s a ∈ maximalIdeal A :=
  w.test

example (s : Multiset ι) : w.op s (w.monomial s) ∉ maximalIdeal A :=
  fun e => (w.diagonal s s).mp e rfl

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

example (I : Ideal A) : Module.finrank ℂ (w.rows I k) = profile α I k :=
  w.rank I k

include w
example (I : Ideal A) : profile α I k = 0 ↔ I ≤ maximalIdeal A ^ (k+1) :=
  w.order_iff I k

example : profile α ⊤ k = Fintype.card (Cut ι k) := w.full k

example (I : Ideal A) : profile α I k ≤ Fintype.card (Cut ι k) := w.bound I k

end
end Example4
