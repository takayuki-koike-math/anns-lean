import ANNS.ChapterIII.SamuelCompactResolution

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
open NaturalTower Reduction Monomial.Separation
variable {A B C Z K : Set R.space} {W Y : Set T.space} {P : Set S.space} {m k : ℕ}
variable {ρ : S ⟶ T} {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

example (h : IsComplexManifold S) (e : Over π A) (v : Over ρ W)
    (l : W ⊆ π.val.base ⁻¹' (singular R \ K)) : K ∩ singular R ⊆ A :=
  touched h e v l

example (h : IsComplexManifold T) (b : Tower π (singular R)) (d : Detects R K) :
    ∃ (A : Set R.space) (_ : Thin R A) (T : LocRingSpC) (π : T ⟶ R) (k : ℕ)
    (_ : Steps π A k) (W : Set T.space), Smooth T W ∧
    W ⊆ π.val.base ⁻¹' singular R ∧ singular R ⊆ A ∪ π.val.base '' W :=
  d.reached h b

example (h : IsComplexSpace R) (hr : Reduced R) (d : Detects R K) (e : ¬ Reached R) :
    ¬ DesingularizationInput := fun a => e (necessary a h hr d)

end
end Example0

section Example1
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

open Parallel
variable (u : IsComplexSpace R) (v : Reduced R)
include u v

example : ∀ U : Opens R.space, _root_.IsConnected (singular (R.restrict U)) →
      IsCompact (singular (R.restrict U)) → Parallel.Resolvable (R.restrict U) :=
  component_test u v

example (c : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) :=
  compact_input u v c

example {ι : Type} [Countable ι] {P₁ : Parallel.Family ι R}
    (q : P₁.Partition) (c : ∀ i, IsCompact (singular (P₁.obj i))) :
    Parallel.Resolved R := separated_pieces u v q c

example {ι : Type} [Countable ι] {b₀ : R.space → ι} (t : IsLocallyConstant b₀)
    (c : ∀ i, IsCompact (singular (R.restrict (region t i)))) :
    Parallel.Resolved R := locally_constant_pieces u v t c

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

variable {σ : Type} {T : Transport β ι} {G : σ → Multiset ι → B}
    {J : Ideal B} {g : Multiset ι → B}
    (v₀ : ∀ i j, T.act i (G j) = 0) (h : Preserves T J)

example (i j : ι) :
    T.act i (pushVar j g) = pushVar j (T.act i g) + T.rate i • pushVar j g +
      (if i = j then g else 0) := T.act_pushVar i j g

include v₀ h

example (s : Multiset ι) (a : g ∈ pool G)
    (e : ∀ t : Multiset ι, t.card < s.card → g t ∈ J) :
    ∃ y ∈ pool G, y s ∈ J ∧ ∀ t : Multiset ι, t.card ≤ s.card → t ≠ s → y t = g t :=
  Transport.adjust v₀ h a e

example [Fintype ι] (a : g ∈ pool G) (e : g 0 ∈ J) (n : ℕ) :
    ∃ y ∈ pool G, y 0 = g 0 ∧ ∀ t : Multiset ι, t.card ≤ n → y t ∈ J :=
  Transport.finite_rows v₀ h a e n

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

open Monomial Reduction Monomial.Separation Parallel

example : PersistsHigh := persistsHigh
example : StrongLowering := strong_lowering

example (a : PresentationOfSize A m)
    (g₀ : Γ.Generated) (z : Γ.Keeps A) (c : IsCompact K) : Lowering Γ A K :=
  embedded_lowering a g₀ z c

example [CompactSpace R.space] (u : IsComplexSpace R) (v : Reduced R) :
    FiniteResolution R := compact_resolution u v

example (u : IsComplexSpace R) (v : Reduced R) (c : IsCompact (singular R)) :
    FiniteResolution R := compact_singular_resolution u v c

example (u : IsComplexSpace R) (v : Reduced R) (c : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
    IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
    (∃ n, Steps π (singular R) n) ∧
    ∃ t : Tower π (singular R), IdentityGluing.Prefix.Stationary t ∧ ∀ U : Opens R.space,
      {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite :=
  compact_singular_resolution u v c

end
end Example3
