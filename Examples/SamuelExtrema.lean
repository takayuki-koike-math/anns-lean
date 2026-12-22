import ANNS.ChapterIII.SamuelExtrema

section Example0
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}
variable [Fintype ι] {H : ℕ → ℕ} {X : Type} [TopologicalSpace X]
    {K : Set X} {F : X → ℕ → ℕ}

example : WellFounded (fun u v : {H // Realized ι H} => Better u.val v.val) :=
  better_wf ι

example {C : (ℕ → ℕ) → Prop} (r : Realized ι H)
    (step : ∀ V, Realized ι V → (∀ U, Realized ι U → Better U V → C U) → C V) :
    C H := r.induction step

example (l : LowerRanks F) (r : ∀ x, Realized ι (F x)) :
    IsOpen {x | AtLeast (F x) H} := l.open_bound r H

example (l : LowerRanks F) (c : IsCompact K) (h : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, AtLeast (F y) (F x) := l.minimum c h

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
example (a : IsComplexManifold R) [LocallyRingedSpace.IsOpenImmersion π.val] :
    ranks (A.pull π) y = ranks A (π.val.base y) := ranks_pull A a π y

example (a : IsComplexManifold R) : ranks A x k = 0 ↔ x ∈ locus A.ideal (k+1) :=
  order_at a A x k

example (a : IsComplexManifold R) (v : Γ.Keeps A) (b : ℕ → ℕ) :
    Γ.Fixed {x | ranks A x = b} := ranks_fixed a v b

example (a : PresentationOfSize A n) (l : LowerRanks (ranks A))
    (c : IsCompact K) (e : K.Nonempty) :
    ∃ H, Realized (Fin n) H ∧ K ⊆ {x | AtLeast (ranks A x) H} ∧ ∃ x ∈ K, ranks A x = H :=
  ranks_minimum a l c e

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
example (g : IsComplexManifold R) : LowerRanks (ranks A) := lower_ranks A g

example (a : PresentationOfSize A n) (c : IsCompact K) (e : K.Nonempty) :
    ∃ H, Realized (Fin n) H ∧ K ⊆ {x | AtLeast (ranks A x) H} ∧ ∃ x ∈ K, ranks A x = H :=
  Samuel.minimum a c e

example (a : PresentationOfSize A n) (H : ℕ → ℕ) :
    IsOpen {x | AtLeast (ranks A x) H} := Samuel.lower_open a H

example (g : IsComplexManifold R) (H : ℕ → ℕ) : IsClosed {x | AtLeast H (ranks A x)} :=
  Samuel.upper_closed A g H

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
variable {M : Marked.FiniteIdeal R} {ε : LocalRing R x}

example (v : StrictData A B M) (t : IsComplexManifold R) (b : Stage π Z) :
    StrictData (A.pull π) (B.properTransform b)
      (M.pull π * (Marked.Route.blow b).exceptionalProduct t) :=
  v.blow b t

example (v : StrictData A B M) (t : IsComplexManifold R)
    (q : M.atPoint x = Ideal.span {ε}) : Cancels (B.atPoint x) ε := v.cancels t q

example (v : StrictData A B M) (t : IsComplexManifold R)
    (q : M.atPoint x = Ideal.span {ε}) (z : LocalRing R x) :
    z ∈ B.atPoint x ↔ ∃ n : ℕ, ε^n * z ∈ A.atPoint x := v.saturated t q z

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
variable {J : Ideal B} {ε : B} {g : Multiset ι → B} {w : Transport β ι} {f : A →+* B}

example (r : Cancels J ε) (h : ε^k • g ∈ w.space J) : g ∈ w.space J :=
  Transport.cancel (r.pow _) h

example (h : g ∈ w.space J) (i : ι) : w.act i g ∈ w.space J :=
  Transport.act_mem h i

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (a₀ : Samuel.Axes α ι)

example (h : LogLift α β f ε) :
    ∃ w : Transport β ι, ∀ a, f a ∈ J → scaled a₀ f ε a ∈ w.space J := by
  obtain ⟨w,t⟩ := lifts h a₀
  exact ⟨w,fun _ e => t.scaled_mem e⟩

end
end Example4
