import ANNS.ChapterIII.SamuelPersistence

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

open Marked.Samuel

open scoped Topology
variable (b₀ : IsComplexSpace R) (E : ℕ → Set R.space) (v : ∀ i, AnalyticSubset R (E i))
include b₀ v

example (t : Antitone E) (x : R.space) :
    ∃ k, ∀ᶠ y in 𝓝 x, y ∈ E k → ∀ i, y ∈ E i := stable_near b₀ v t x

example (t : Antitone E) (c : IsCompact K) :
    ∃ k, K ⊆ interior {x | x ∈ E k → ∀ i, x ∈ E i} := stable_compact b₀ v t c

example (c : IsCompact K) :
    ∃ k, K ⊆ interior {x | (∀ i, i ≤ k → x ∈ E i) → ∀ i, x ∈ E i} := uniform_tests b₀ v c

example : AnalyticSubset R {x | ∀ i, x ∈ E i} := analytic_tests b₀ v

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
    (w : Samuel.Axes α ι) {I : Ideal A} {L J : Ideal B} {f : A →+* B}
    {ε : B} {H : ℕ → ℕ} {C : ℕ}

example (i : Tests H k C) : 0 < mark i := mark_pos i

variable (b : Fintype.card (Cut ι k) ≤ C)
include w b

example : Checks α I H k C f ε L ↔ Threshold w I H k f ε L := checks_iff w b

example (c : Checks α I H k C f ε L) (l : 1 ≤ k) (e : H 1 = 0) :
    Ideal.map f I ≤ Ideal.span {ε} * L := Checks.first w b c l e

example (o : MonomialOrder ι) (u : AtLeast (profile α I) H) :
    Checks α I H k C (RingHom.id A) 1 (maximalIdeal A) ↔
      ∀ i, i ≤ k → H i = profile α I i := Checks.base_iff (w := w) b u o

end
end Example1

section Example2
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

open Marked.Samuel

variable {M : Marked.FiniteIdeal R} {H₀ : ℕ → ℕ} {c₀ l₀ : ℕ}

example (a₀ : Γ.Keeps A) (p₀ : Dense A.ideal.supportᶜ) (k c₀ : ℕ) :
    ∃ (M : Marked.FiniteIdeal R) (n : ℕ), Marker h Γ A H₀ k c₀ M n :=
  marker h a₀ p₀ H₀ k c₀

example (u : Marker h Γ A H₀ l₀ c₀ M n) (g : Γ.Generated) (c : IsCompact K) :
    EquivariantResolution Γ ∅ M n K :=
  u.resolve g (FixedBoundary.empty Γ h) c

example (u : Marker h Γ A H₀ l₀ c₀ M n) (f : r.Follow M n D) :
    ∃ (F : Marked.FiniteIdeal T) (E : Tests H₀ l₀ c₀ → Marked.FiniteIdeal T),
      r.Follow A 1 F ∧ (∀ i, r.Follow (testSheaf h A i) (mark i) (E i)) ∧
        ∀ y : T.space, y ∈ locus D.ideal n ↔ y ∈ locus F.ideal 1 ∧
          ∀ i, y ∈ locus (E i).ideal (mark i) :=
  u.split_all f

end
end Example2

section Example3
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

open Marked.Samuel

variable {M : Marked.FiniteIdeal R} {N : Marked.FiniteIdeal T} {H₀ : ℕ → ℕ} {l₀ : ℕ}
    (u : PresentationOfSize A m) (v : PresentationOfSize D m)
    (p₁ : Marker h Γ A H₀ l₀ (rowCount m l₀) M n) (f : r.Follow M n N)
    (b₁ : StrictData (A.pull π) D (r.exceptionalProduct h))
    (t₀ : Window (Fin m) H₀ l₀) (q₀ : AtLeast (ranks A (π.val.base y)) H₀)
include u p₁ f t₀ q₀

example {ε : LocalRing T y} (e : (r.exceptionalProduct h).atPoint y = Ideal.span {ε})
    (u₀ : H₀ 1 = 0) (c : y ∈ locus N.ideal n) :
    ∀ i, i ≤ l₀ → H₀ i = ranks A (π.val.base y) i :=
  Marker.active u p₁ f e u₀ t₀ c q₀

include v b₁

example : AtLeast (ranks D y) H₀ := Marker.lower u v p₁ f b₁ t₀ q₀

example (u₀ : H₀ 1 = 0) (c : y ∉ locus N.ideal n) : Better (ranks D y) H₀ :=
  Marker.improves u v p₁ f b₁ t₀ q₀ u₀ c

end
end Example3

section Example4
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

open Marked.Samuel

open Monomial Reduction Monomial.Separation Parallel
variable (p₀ : PersistsHigh) {H₀ : ℕ → ℕ}

example (a : PresentationOfSize A m) (g₀ : Γ.Generated) (z : Γ.Keeps A)
    (c : IsCompact K) (t : Realized (Fin m) H₀)
    (u : K ⊆ {x | AtLeast (ranks A x) H₀}) : Lowering Γ A K :=
  PersistsHigh.from_profile p₀ t a g₀ z c u

example (a : PresentationOfSize A m) (g₀ : Γ.Generated) (z : Γ.Keeps A)
    (c : IsCompact K) : Lowering Γ A K :=
  PersistsHigh.embedded p₀ a g₀ z c

example (p : PersistsHigh) : StrongLowering := PersistsHigh.strong p

example (u : IsComplexSpace R) (v : Reduced R) (c : IsCompact (singular R)) :
    FiniteResolution R := PersistsHigh.finite p₀ u v c

end
end Example4

section Example5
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

open Marked.Samuel

variable {H₀ : ℕ → ℕ}

example (i l : ℕ) : AnalyticSubset R {x | ranks A x i ≤ l} :=
  analytic_rank h A i l

example : AnalyticSubset R {x | ∀ i, ranks A x i ≤ H₀ i} :=
  analytic_bounds h A H₀

example (a : PresentationOfSize A m) (c : IsCompact K)
    (u : K ⊆ {x | AtLeast (ranks A x) H₀}) :
    ∃ (k : ℕ) (U : Opens R.space), K ⊆ U ∧ RankBounds (A.pull (inclusion R U)) m H₀ k :=
  choose_bounds a c u

end
end Example5
