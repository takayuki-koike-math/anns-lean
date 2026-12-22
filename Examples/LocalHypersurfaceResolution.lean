import ANNS.ChapterIII.LocalHypersurfaceResolution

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




example (h : IsComplexSpace T) (hr : Reduced T) (k : IsCompact (singular T))
    (d : ∀ x ∈ singular T, ∃ (S R : LocRingSpC) (i : S ⟶ T) (j : S ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧
      ClosedEmbedding.Presentation j ∧ Hypersurface R (range j.val.base)) :
    FiniteResolution T := locally_hypersurface_2_72 h hr k d

example (h : IsComplexSpace T) (hr : Reduced T) (k : IsCompact (singular T))
    (d : LocallyHypersurface T) :
    ∃ (S : LocRingSpC) (q : S ⟶ T), LogResolution (singularIdeal T) q := by
  obtain ⟨S,q,g,_,_,_,⟨_,s⟩,_⟩ := locally_hypersurface_2_72 h hr k d
  exact (resolve_singular_iff h hr k).mpr ⟨S,q,_,g,s⟩

example (h : IsComplexSpace T) (hr : Reduced T) (k : IsCompact (singular T))
    (d : LocallyHypersurface T) :
    ∃ (S : LocRingSpC) (q : S ⟶ T), IsComplexManifold S ∧
      Modification.Over q (singular T) ∧ Simple S (q.val.base ⁻¹' singular T) ∧
      ∃ n, Steps q (singular T) n := by
  obtain ⟨S,q,g,a,_,b,c,_⟩ := locally_hypersurface_2_72 h hr k d
  exact ⟨S,q,g,a,b,c⟩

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



open MinimalAmbient ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel
open scoped Topology
variable {f g₀ : T ⟶ R} {j : T ⟶ A.carrierSpace}

example (v : vanishing R A.ideal.support = A.ideal)
    [LocallyRingedSpace.IsOpenImmersion j.val]
    (w : A.embed.val.base (j.val.base y) ∈ locus A.ideal 2) :
    MinimalAt (j ≫ A.embed) y := on_sheet v w

example (u : MinimalAt f y) (w : MinimalAt g₀ y)
    (a : ModeledAt R (f.val.base y) n) : ModeledAt R (g₀.val.base y) n :=
  u.modeled w h a

example (u : MinimalAt f y) (w : MinimalAt g₀ y)
    (a : ModeledAt R (f.val.base y) (n+1)) :
    ∃ (Ω : Opens (H (n+1))) (i j : model Ω ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
      ∀ᶠ z in 𝓝 y, ∃ p : Ω, i.val.base p = f.val.base z ∧ j.val.base p = g₀.val.base z :=
  u.overlap w h a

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


example (u : SheetCover Γ A K X p) :
    ∃ (L : LocRingSpC) (l : L ⟶ T) (k : ℕ), IsComplexManifold L ∧ Steps l X k :=
  u.resolves

example (u : SheetCover Γ A K (singular T) p) :
    ∃ (S : LocRingSpC) (f : S ⟶ T), LogResolution (singularIdeal T) f := u.log

example (a : Hypersurface R A.ideal.support) (e : vanishing R A.ideal.support = A.ideal)
    (h : IsComplexSpace T) (hr : Reduced T) (c : IsCompact K) (d : OpenSheets p)
    (s : Synced (A := A) (ambientPairs A) p)
    (b : singular T ⊆ p.val.base '' (A.embed.val.base ⁻¹' K)) :
    FiniteResolution T := (SheetCover.of_synced a e h hr c d s b).finite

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



example (a : Hypersurface R A.ideal.support)
    (e : vanishing R A.ideal.support = A.ideal) :
    singular A.carrierSpace = A.embed.val.base ⁻¹' locus A.ideal 2 :=
  Marked.FiniteIdeal.singular_iff a e

example (d : OpenSheets p) (a : Hypersurface R A.ideal.support)
    (e : vanishing R A.ideal.support = A.ideal) :
    Synced (A := A) (ambientPairs A) p := d.synced a e

example {f : S ⟶ T} (d : OpenSheets f) (h : IsComplexSpace T) (hr : Reduced T)
    (c : IsCompact (singular T)) (r : singular T ⊆ range f.val.base)
    (k : IsComplexSpace S) (kr : Reduced S)
    (b : ClosedEmbedding.Presentation α) (a : Hypersurface R (range α.val.base)) :
    FiniteResolution T :=
  d.finite_of_hypersurface h hr c r k kr b a

end
end Example3
