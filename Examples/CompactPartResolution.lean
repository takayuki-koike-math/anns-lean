import ANNS.ChapterIII.CompactPartResolution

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

open Reduction Monomial.Separation IdentityGluing IdentityGluing.OpenRestriction
open Resolution.Marked.CompactPart
variable {A B : Marked.FiniteIdeal R} {Γ : Comparisons R}
variable {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {ρ : S ⟶ T} {q : S ⟶ L}

example (h : IsComplexSpace T) (hr : Reduced T) (k : IsCompact X)
    (b : ∀ y ∈ X ∩ singular T, EmbeddingAtMost T y (n+1)) :
    ∃ (R : LocRingSpC) (A : Marked.FiniteIdeal R) (p : A.carrierSpace ⟶ T) (K : Set R.space),
      CompactPart.Cover (ambientPairs A) A n K p X :=
  CompactPart.start h hr k b

example (a : CompactPart.Cover Γ A n K p₀ X) :
    ∃ (L : LocRingSpC) (j : L ⟶ T) (q : A.carrierSpace ⟶ L),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ X ⊆ range j.val.base ∧
      large L n ⊆ range q.val.base ∧ CompactPart.Cover Γ A n K q (j.val.base ⁻¹' X) :=
  a.prepare

example (a : CompactPart.Cover Γ A n K p₀ X) (e : locus A.ideal 2 ⊆ Kᶜ) :
    ∀ y ∈ X ∩ singular T, EmbeddingAtMost T y n := a.cleared e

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

open Reduction Monomial.Separation IdentityGluing IdentityGluing.OpenRestriction
open Resolution.Marked.CompactPart
variable {A B : Marked.FiniteIdeal R} {Γ : Comparisons R}
variable {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {ρ : S ⟶ T} {q : S ⟶ L}

example (h : IsComplexSpace R) (hr : Reduced R) (a : K ⊆ Reduction.regular R) : Near R K :=
  Near.regular h hr a

example (h : Near T (π.val.base ⁻¹' K)) (s : Steps π (singular R) n)
    (a : Over π (singular R)) : Near R K := h.compose s a

example (h : Near T (π.val.base ⁻¹' K)) (b : Stage π Z) (z : Z ⊆ singular R) :
    Near R K := h.stage b z

example (h : Near R K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (S : LocRingSpC) (f : S ⟶ R.restrict U) (m : ℕ),
      IsComplexManifold S ∧ Steps f (singular (R.restrict U)) m :=
  h.ordinary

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

open Reduction Monomial.Separation IdentityGluing IdentityGluing.OpenRestriction
open Resolution.Marked.CompactPart
variable {A B : Marked.FiniteIdeal R} {Γ : Comparisons R}
variable {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {ρ : S ⟶ T} {q : S ⟶ L}

example (h : IsComplexSpace R) (r : Reduced R) (k : IsCompact K) : LogNear R K :=
  log_near h r k

example (h : IsComplexSpace R) (r : Reduced R) (k : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ HasLog (R.restrict U) ∧ FiniteResolution (R.restrict U) :=
  finite_near h r k

example (h : IsComplexSpace R) (r : Reduced R) (U : Opens R.space)
    (k : IsCompact (closure (U : Set R.space))) :
    FiniteResolution (R.restrict U) :=
  finite_window h r U k

example (h : IsComplexSpace R) (r : Reduced R) (U : Opens R.space)
    (k : IsCompact (closure (U : Set R.space))) :
    ∃ (T : LocRingSpC) (f : T ⟶ R.restrict U),
      LogResolution (singularIdeal (R.restrict U)) f :=
  log_window h r U k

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

open Reduction Monomial.Separation IdentityGluing IdentityGluing.OpenRestriction
open Resolution.Marked.CompactPart
variable {A B : Marked.FiniteIdeal R} {Γ : Comparisons R}
variable {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {ρ : S ⟶ T} {q : S ⟶ L}

example (h : IsComplexSpace R) (r : Reduced R) (k : IsCompact K) :
    Near R K := smoothed h r k

example (h : IsComplexSpace R) (r : Reduced R) (k : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      SheetCover.Resolves (R.restrict U) (singular (R.restrict U)) :=
  (smoothed h r k).ordinary

example (h : IsComplexSpace R) (r : Reduced R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (k : IsCompact (closure (range π.val.base))) :
    SheetCover.Resolves T (singular T) := open_relative h r π k

example (h : IsComplexSpace R) (r : Reduced R) (U : Opens R.space)
    (k : IsCompact (closure (U : Set R.space))) :
    SheetCover.Resolves (R.restrict U) (singular (R.restrict U)) :=
  smooth_window h r U k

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

open Reduction Monomial.Separation IdentityGluing IdentityGluing.OpenRestriction
open Resolution.Marked.CompactPart
variable {A B : Marked.FiniteIdeal R} {Γ : Comparisons R}
variable {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {ρ : S ⟶ T} {q : S ⟶ L}

example (h : IsComplexSpace R) (r : Reduced R) (k : IsCompact (closure (K ∩ singular R))) :
    LogNear R K :=
  log_singular h r k

example (h : IsComplexSpace R) (r : Reduced R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (k : IsCompact (closure (i.val.base '' singular S))) : HasLog S :=
  log_open h r i k

example (h : IsComplexSpace R) (r : Reduced R) (k : IsCompact K) :
    ∃ d : ℕ, ∀ {S : LocRingSpC} (v : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion v.val],
      v.val.base '' singular S ⊆ K → Desingularizes S d :=
  uniform_length h r k

example (a : LogBound π d) [LocallyRingedSpace.IsOpenImmersion i.val]
    {f : L ⟶ S} (e : IdentityGluing.Square i f π) : LogBound f d :=
  a.pull e

end
end Example4
