import ANNS.ChapterIII.LogResolutionTheorem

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
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}


open TopologicalSpace Filter
open Resolution.Marked
attribute [local instance] OpenLift.incl_open
variable {J F : DefiningIdeal R} {Z : Set R.space} {d m k : ℕ}

open SurfaceDescent.Curve
variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

open SurfaceDescent
variable {A B : Marked.FiniteIdeal R} {K : Set R.space}

open StrictBlowup.RegularCenter
variable (b : Stage π Z) 

variable {D E : Marked.FiniteIdeal T} {r : Marked.Route π k}

open AnalyticGeometry.Codimension

open Nat (factorial)
variable {Y : Set T.space} {C : Marked.FiniteIdeal R}

variable {M : Marked.FiniteIdeal R} {N : Marked.FiniteIdeal T}

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)



open Monomial
variable {f f' : S ⟶ T} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}
    {H₂ C₁ : Marked.FiniteIdeal T}


variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L} {q : L ⟶ S}
    {Γ₀ : Comparisons S} {P G : Marked.FiniteIdeal S} {V : Set S.space}


variable {ℬ : Bridges R T} {Γ : Comparisons R} {Δ₁ : Comparisons T}
    {X : Set T.space} {i : S ⟶ R}

variable {α : S ⟶ R} {β : L ⟶ T} {ℭ : Bridges S L}

example (v : ℬ.Aligned Γ Δ₁ A D n)
    [LocallyRingedSpace.IsOpenImmersion α.val] :
    (ℬ.above α β).Aligned (Γ.carry α) (Δ₁.carry β) (A.pull α) (D.pull β) n :=
  v.chart α β

example (c : ℬ.Covers (Z ∩ K)) (a : IsClosed Z) (v : ℬ.MapsInto K X)
    [LocallyRingedSpace.IsOpenImmersion β.val] (p : X ⊆ range β.val.base) :
    ∃ (S : LocRingSpC) (α : S ⟶ R), LocallyRingedSpace.IsOpenImmersion α.val ∧
      K ⊆ range α.val.base ∧ (ℬ.above α β).Covers (α.val.base ⁻¹' Z) :=
  c.shrink a v β p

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
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}


open TopologicalSpace Filter
open Resolution.Marked
attribute [local instance] OpenLift.incl_open
variable {J F : DefiningIdeal R} {Z : Set R.space} {d m k : ℕ}

open SurfaceDescent.Curve
variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

open SurfaceDescent
variable {A B : Marked.FiniteIdeal R} {K : Set R.space}

open StrictBlowup.RegularCenter
variable (b : Stage π Z) 

variable {D E : Marked.FiniteIdeal T} {r : Marked.Route π k}

open AnalyticGeometry.Codimension

open Nat (factorial)
variable {Y : Set T.space} {C : Marked.FiniteIdeal R}

variable {M : Marked.FiniteIdeal R} {N : Marked.FiniteIdeal T}

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)



open Monomial
variable {f f' : S ⟶ T} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}
    {H₂ C₁ : Marked.FiniteIdeal T}


variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L} {q : L ⟶ S}
    {Γ₀ : Comparisons S} {P G : Marked.FiniteIdeal S} {V : Set S.space}


variable {ℬ : Bridges R T} {Γ : Comparisons R} {Δ₁ : Comparisons T}
    {X : Set T.space} {i : S ⟶ R}

variable {α : S ⟶ R} {β : L ⟶ T} {ℭ : Bridges S L}

example (v : ℬ.Aligned Γ Δ₁ A D n) (g : Γ.Generated) (p : ℬ.Agrees Γ Y)
    (b : Stage α (ℬ.transfer Y)) (t : Stage β Y)
    (a : AlongCenter A.ideal (ℬ.transfer Y) (n+1)) (d : AlongCenter D.ideal Y (n+1)) :
    (ℬ.above α β).Aligned (Γ.carry α) (Δ₁.carry β) (A.up b a) (D.up t d) n :=
  v.blow h ht g p b t a d

example (v : ℬ.Aligned Γ Δ₁ A D n) (z : Labelled T X) (g : Γ.Generated) (a : Γ.Keeps A)
    (c : ℬ.Covers (locus A.ideal (n+1) ∩ K))
    (m : ℬ.MapsInto Z X) (y : ℬ.MapsInto K Y)
    (u : EquivariantResolution Δ₁ X D (n+1) Y) :
    EquivariantResolution Γ Z A (n+1) K :=
  v.resolve h z g a c m y u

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
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}


open TopologicalSpace Filter
open Resolution.Marked
attribute [local instance] OpenLift.incl_open
variable {J F : DefiningIdeal R} {Z : Set R.space} {d m k : ℕ}

open SurfaceDescent.Curve
variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

open SurfaceDescent
variable {A B : Marked.FiniteIdeal R} {K : Set R.space}

open StrictBlowup.RegularCenter
variable (b : Stage π Z) 

variable {D E : Marked.FiniteIdeal T} {r : Marked.Route π k}

open AnalyticGeometry.Codimension

open Nat (factorial)
variable {Y : Set T.space} {C : Marked.FiniteIdeal R}

variable {M : Marked.FiniteIdeal R} {N : Marked.FiniteIdeal T}

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)



open Monomial
variable {f f' : S ⟶ T} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}
    {H₂ C₁ : Marked.FiniteIdeal T}


variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L} {q : L ⟶ S}
    {Γ₀ : Comparisons S} {P G : Marked.FiniteIdeal S} {V : Set S.space}


variable {ℬ : Bridges R T} {Γ : Comparisons R} {Δ₁ : Comparisons T}
    {X : Set T.space} {i : S ⟶ R}

variable {α : S ⟶ R} {β : L ⟶ T} {ℭ : Bridges S L}

example (v : MaximalOrder A.ideal (n+1)) :
    AxesNear A n (fun _ : Empty => (∅ : Set R.space)) := AxesNear.initial h v

example (u : AxesNear A n ℱ) (d : Boundary ℱ)
    (a : AlongCenter A.ideal Z (n+1)) (o : CompatibleCenter ℱ Z) :
    AxesNear (A.up b a) n (after π ℱ Z) := u.blow d b a o

example (w : AxesNear A n ℱ) (hc : IsCompact K) :
    ∃ (σ : Type) (_ : Fintype σ) (v : σ → AxisWindow A n ℱ),
      ∀ x ∈ locus A.ideal (n+1) ∩ K, ∃ i, x ∈ (v i).region :=
  w.finite h hc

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
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}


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

example (d : ℕ) : EquivariantMaximal d := equivariant_finite d

example (g : Γ.Generated) (z : FixedBoundary Γ Z) (v : Γ.Keeps A)
    (hc : IsCompact K) (hn : 0 < n) (q : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    EquivariantResolution Γ Z A n K :=
  resolve_marked g z v hc hn q

example (hi : I.IsCoherent) (hnz : NonzeroOnComponents I) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  Marked.theorem_2_71 h hi hnz hc

example (hi : I.IsCoherent) (hnz : NonzeroOnComponents I) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      LogResolution (Resolution.restrict I U) π := by
  obtain ⟨U,hU,T,π,a,_⟩ := Marked.theorem_2_71 h hi hnz hc
  exact ⟨U,hU,T,π,a⟩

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
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}


open TopologicalSpace Filter
open Resolution.Marked
attribute [local instance] OpenLift.incl_open
variable {J F : DefiningIdeal R} {Z : Set R.space} {d m k : ℕ}

open SurfaceDescent.Curve
variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

open SurfaceDescent
variable {A B : Marked.FiniteIdeal R} {K : Set R.space}

open StrictBlowup.RegularCenter
variable (b : Stage π Z) 

variable {D E : Marked.FiniteIdeal T} {r : Marked.Route π k}

open AnalyticGeometry.Codimension

open Nat (factorial)
variable {Y : Set T.space} {C : Marked.FiniteIdeal R}

variable {M : Marked.FiniteIdeal R} {N : Marked.FiniteIdeal T}

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)



open Monomial
variable {f f' : S ⟶ T} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}
    {H₂ C₁ : Marked.FiniteIdeal T}


variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L} {q : L ⟶ S}
    {Γ₀ : Comparisons S} {P G : Marked.FiniteIdeal S} {V : Set S.space}


variable {ℬ : Bridges R T} {Γ : Comparisons R} {Δ₁ : Comparisons T}
    {X : Set T.space} {i : S ⟶ R}

variable {α : S ⟶ R} {β : L ⟶ T} {ℭ : Bridges S L}

open AxisWindow
variable {σ : Type} [Fintype σ] (u : σ → AxisWindow A n ℱ)

example : Contact (crossing u).manifold (A.pull (family u).projection) n (equation u) :=
  AxisWindow.contact u

example : IsCompact (targets u) := compact_targets u

example (e : ∀ x ∈ K, ∃ i, x ∈ (u i).region) :
    (Bridges.overMap (family u).projection (targets u)).Covers K :=
  AxisWindow.covers u e

end
end Example4
