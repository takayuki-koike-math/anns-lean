import ANNS.ChapterIII.EmbeddingDimensionDescent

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


example (k : IsComplexSpace T) (hr : Reduced T) :
    EmbeddingAtMost T y n ↔ ∃ d ≤ n, EmbedsAt T y d :=
  EmbeddingAtMost.iff_presentation k hr

example (k : IsComplexSpace T) (hr : Reduced T) :
    IsOpen {y | EmbeddingAtMost T y n} := EmbeddingAtMost.open_set k hr n

example (k : IsComplexSpace T) (hr : Reduced T) (c : IsCompact (singular T)) :
    ∃ n : ℕ, ∀ y ∈ singular T, EmbeddingAtMost T y n :=
  EmbeddingAtMost.compact k hr c

example (k : IsComplexSpace T) (hr : Reduced T)
    (u : ∀ x ∈ singular T, EmbeddingAtMost T x (n+1)) (a : y ∈ large T n) :
    EmbedsAt T y (n+1) := large_ambient k hr u a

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

example (v : MinimalAmbient.MinimalAt π y) (b : ModeledAt R (π.val.base y) n) :
    EmbeddingAtMost T y m ↔ n ≤ m := v.bound_iff h b

example (e : vanishing R A.ideal.support = A.ideal) (d : Dense A.ideal.supportᶜ) :
    A.embed.val.base ⁻¹' locus A.ideal 2 ⊆ singular A.carrierSpace :=
  Marked.FiniteIdeal.high_singular h e d

example (b : ModeledAt R (A.embed.val.base x₀) (n+1))
    (v : A.embed.val.base x₀ ∉ locus A.ideal 2) : EmbedsAt A.carrierSpace x₀ n :=
  Marked.FiniteIdeal.lower_chart h b v

example (e : vanishing R A.ideal.support = A.ideal)
    (b : ModeledAt R (A.embed.val.base x₀) (n+1)) :
    EmbeddingAtMost A.carrierSpace x₀ n ↔ A.embed.val.base x₀ ∉ locus A.ideal 2 :=
  Marked.FiniteIdeal.embedding_iff h e b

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


example (k : IsComplexSpace T) (hr : Reduced T) (u : EmbedsAt T y n)
    (hy : y ∈ singular T) :
    ∃ (R : LocRingSpC) (B : Marked.FiniteIdeal R) (i : B.carrierSpace ⟶ T),
      PresentationOfSize B n ∧ LocallyRingedSpace.IsOpenImmersion i.val ∧
      y ∈ range i.val.base := u.nowhere k hr hy

example (b : PresentationOfSize A (n+1)) (u : OpenSheets p) :
    Synced (A := A) (ambientPairs A) p := b.synced u

example (k : IsComplexSpace T) (hr : Reduced T) (c : IsCompact (singular T))
    (b : ∀ y ∈ singular T, EmbeddingAtMost T y (n+1)) :
    ∃ (R : LocRingSpC) (A : Marked.FiniteIdeal R) (q : A.carrierSpace ⟶ T) (K : Set R.space),
      PresentationOfSize A (n+1) ∧ OpenSheets q ∧ Synced (A := A) (ambientPairs A) q ∧
      IsCompact K ∧ large T n ⊆ q.val.base '' (A.embed.val.base ⁻¹' K) ∧
      A.embed.val.base ⁻¹' locus A.ideal 2 = q.val.base ⁻¹' large T n :=
  large_charts k hr c b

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

example (t : Z ⊆ locus A.ideal 2) :
    locus (A.properTransform b).ideal 2 ⊆ π.val.base ⁻¹' locus A.ideal 2 :=
  A.proper_high h b t

example (a : Γ.Keeps A) (e : Γ.Generated) (w : Γ.Fixed Z) :
    (Γ.carry π).Keeps (A.properTransform b) := a.proper e b w

example (v : PresentationOfSize A (n+1)) (t : Z ⊆ locus A.ideal 2) :
    ∃ g : (A.properTransform b).carrierSpace ⟶ A.carrierSpace,
      g ≫ A.embed = (A.properTransform b).embed ≫ π ∧ Stage g (A.embed.val.base ⁻¹' Z) :=
  A.proper_stage v.manifold b
    (t.trans ((locus_anti A.ideal (by decide : 1 ≤ 2)).trans (locus_one _).le))
    (v.center_dense t)

example (v : PresentationOfSize A n) :
    PresentationOfSize (A.properTransform b) n := v.proper b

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

example (u : TopCover Γ A n K p) (e : locus A.ideal 2 ⊆ Kᶜ) :
    ∀ y ∈ singular T, EmbeddingAtMost T y n := u.cleared e

example (u : TopCover Γ A n K p)
    [LocallyRingedSpace.IsOpenImmersion α.val] (w : K ⊆ range α.val.base) :
    ∃ q : (A.pull α).carrierSpace ⟶ T,
      TopCover (Γ.carry α) (A.pull α) n (α.val.base ⁻¹' K) q := u.chart α w

example (u : TopCover Γ A n K p) (v : Stage α Z) (r : Z ⊆ locus A.ideal 2)
    (w : Γ.Fixed Z) :
    ∃ (L : LocRingSpC) (l : L ⟶ T) (V : Set T.space)
      (q : (A.properTransform v).carrierSpace ⟶ L), Stage l V ∧ V ⊆ large T n ∧
      TopCover (Γ.carry α) (A.properTransform v) n (α.val.base ⁻¹' K) q :=
  u.blow v r w

end
end Example4
