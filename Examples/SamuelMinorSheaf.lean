import ANNS.ChapterIII.SamuelMinorSheaf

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

variable {κ : Type} [Fintype κ] (w₁ : Samuel.Axes α κ) (I : Ideal A)

example (s : Multiset κ) :
    ∃ c : Cut ι s.card → A, ∀ a, w₁.op s a = ∑ j, c j * w.op j.val a :=
  w.change w₁ s

example : w₁.minors I k m n = w.minors I k m n := w.minors_eq w₁ I k m n

example : minorIdeal α I k m n = w.minors I k m n := w.intrinsic I k m n

include w
example [IsLocalRing B] [IsNoetherianRing B] (e : A ≃+* B) (t : ∀ z, e (α z) = β z) :
    Ideal.map e.toRingHom (minorIdeal α I k m n) =
      minorIdeal β (I.map e.toRingHom) k m n := by
  obtain ⟨W⟩ := w.symm t
  exact minorIdeal_map W t I k m n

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

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] {p : σ → Multiset ι}
    {L : Ideal B} {G : σ → Multiset ι → B} {U : τ → Multiset ι → B}

example {ν : σ → ℕ} (h : ∀ i, Weight L (ν i) (G i)) (l : n ≤ ∑ i, ν i) :
    (array p G).det ∈ L^(n - grade p) := weight_det h p l

example {ν : σ → ℕ} (h : ∀ i, Weight L (ν i) (G i)) (l : n ≤ ∑ i, ν i)
    (c : σ → B) (ε : B) :
    (array p fun i => (ε^(ν i) * c i) • G i).det ∈ raised ε L n (grade p) :=
  term_bound h p l c ε

example [Fintype τ] {H : ℕ → ℕ} {d₀ : τ → ℕ}
    (h : ∀ i, Weight L (k+1) (G i)) (e : ∀ j, Weight L (d₀ j) (U j))
    (u : ∀ i, i ≤ k → below d₀ i ≤ H i) (c : σ → τ → B) (ε : B) :
    (array p (fun i => ε^(k+1) • G i + ∑ j, (ε^(d₀ j) * c i j) • U j)).det ∈
      raised ε L (required H k (Fintype.card σ)) (grade p) :=
  expansion_bound h e u c ε p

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

variable {σ : Type} [Fintype σ] {z : σ → A} {I : Ideal A} {z₀ : Cut ι k → A}

example (k : ℕ) : ∃ u : Cut ι k → A, IsUnit (w.table Subtype.val u).det :=
  w.full_table k

example (h : IsUnit (w.table Subtype.val z₀).det) (hv : I = Ideal.span (Set.range z)) :
    w.minors I k m n = Ideal.span (Set.range fun q : Picks ι k m n × (Fin m → σ × Cut ι k) =>
      (w.table (indices q.1) (products z₀ z ∘ q.2)).det) :=
  w.minors_span h hv m n

example [DecidableEq σ] {p : σ → Multiset ι} (hp : ∀ i, (p i).card ≤ k)
    (hz : ∀ j, z j ∈ I) (l : grade p ≤ n) :
    (w.table p z).det ∈ w.minors I k (Fintype.card σ) n := w.minor_mem hp hz l

example [DecidableEq σ] {p : σ → Multiset ι} (hp : ∀ i, (p i).card ≤ k)
    (a : (w.table p z).det ≠ 0) :
    Fintype.card σ ≤ Fintype.card (Cut ι k) := w.minor_size hp a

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] [IsLocalRing B]
    {w : Samuel.Axes α ι} {I : Ideal A} {L J : Ideal B} {f : A →+* B}
    {ε b : B} {H : ℕ → ℕ}


variable (W : Samuel.Axes β ι) (o : MonomialOrder ι)
    (a : Passage α β f I J ε) (t : Threshold w I H k f ε L)

include o
omit [IsLocalRing B] in
example (w : Samuel.Axes α ι) (I : Ideal A) (k : ℕ) :
    Threshold w I (profile α I) k (RingHom.id A) 1 (maximalIdeal A) :=
  Threshold.base w o I k

omit [IsLocalRing B] in
example (w : Samuel.Axes α ι) (p : AtLeast (profile α I) H) :
    Threshold w I H k (RingHom.id A) 1 (maximalIdeal A) ↔
      ∀ i, i ≤ k → H i = profile α I i :=
  Threshold.base_iff w o p

variable [IsNoetherianRing B]
include a t W

example (p : AtLeast (profile α I) H)
    (e : ∀ i, i ≤ k → H i = profile β J i) :
    Threshold w I H k f ε (maximalIdeal B) :=
  a.recover W t p o e

example (p : AtLeast (profile α I) H) (l : Window ι H k)
    (u : ¬ Threshold w I H k f ε (maximalIdeal B)) :
    Better (profile β J) H :=
  a.improve W t p o l u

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

example : (minorSheaf h A k m d).ideal.IsCoherent := minorSheaf_coherent h A k m d

example [IsNoetherianRing (LocalRing R x)] :
    (minorSheaf h A k m d).atPoint x =
      minorIdeal (constants R x) (A.atPoint x) k m d := minorSheaf_at h A k m d x

example [LocallyRingedSpace.IsOpenImmersion π.val] (t : IsComplexManifold T) :
    (minorSheaf h A k m d).pull π = minorSheaf t (A.pull π) k m d :=
  minorSheaf_pull h A π t k m d

example (u : Γ.Keeps A) : Γ.Keeps (minorSheaf h A k m d) := minorSheaf_kept h u k m d

end
end Example4
