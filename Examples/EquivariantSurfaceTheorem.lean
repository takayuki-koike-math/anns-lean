import ANNS.ChapterIII.EquivariantSurfaceTheorem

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

example (c : ClosePair h A n x) (w : Z ⊆ locus A.ideal (n+1)) :
    c.left.val.base ⁻¹' Z = c.right.val.base ⁻¹' Z := c.same_inverse w

example (c : ClosePair h A n (π.val.base y))
    (v : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1)) :
    Nonempty (ClosePair (r.manifold h) D n y) := by
  obtain ⟨d,_⟩ := c.sequence v hy
  exact ⟨d⟩

example (v : Corresponds Γ₀ h A n r₁ r₂) (a : r.Follow A (n+1) D)
    (l : s₁ ≫ q = π ≫ r₁) (u : s₂ ≫ q = π ≫ r₂) :
    Corresponds (Γ₀.carry q) (r.manifold h) D n s₁ s₂ :=
  v.lift a l u

variable [LocallyRingedSpace.IsOpenImmersion r₁.val] [LocallyRingedSpace.IsOpenImmersion r₂.val]

example (v : Corresponds Γ₀ h A n r₁ r₂)
    (c : Γ₀.Fixed V) (w : V ⊆ locus P.ideal (n+1))
    (a : Equivalent A (n+1) (P.pull r₁) (n+1))
    (b : Equivalent A (n+1) (P.pull r₂) (n+1)) :
    r₁.val.base ⁻¹' V = r₂.val.base ⁻¹' V := v.center c w a b

example {𝒢 : ι → Set S.space}
    (v : Contact h A n (G.pull r₁)) (w : Contact h A n (G.pull r₂))
    (b : Boundary (augmented (G.pull r₁).ideal.support ℱ))
    (b' : Boundary (augmented (G.pull r₂).ideal.support ℱ))
    (a₁ : P.pull r₁ = A.homogenize h n) (a₂ : P.pull r₂ = A.homogenize h n)
    (t₁ : inverse r₁ 𝒢 = ℱ) (t₂ : inverse r₂ 𝒢 = ℱ) :
    Corresponds (Comparisons.matching P (augmented G.ideal.support 𝒢)) h A n r₁ r₂ :=
  Corresponds.contact v w b b' a₁ a₂ t₁ t₂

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

example (v : ℬ.Agrees Γ Y) (u : ℬ.part i f) :
    i.val.base ⁻¹' ℬ.transfer Y = f.val.base ⁻¹' Y := v.preimage u

example (v : ℬ.Aligned Γ Δ₁ A D n) (a : Γ.Keeps A) (z : Labelled T X)
    (c : ℬ.Covers (locus A.ideal (n+1))) (m : ℬ.MapsInto Z X)
    (t : Stage ρ Y) (l : AlongCenter D.ideal Y (n+1))
    (w : Respects T X Y) (p : Δ₁.Fixed Y) :
    Γ.Fixed (ℬ.transfer Y) ∧ Respects R Z (ℬ.transfer Y) ∧
    AlongCenter A.ideal (ℬ.transfer Y) (n+1) ∧
    ∃ (L : LocRingSpC) (π : L ⟶ R), Stage π (ℬ.transfer Y) :=
  (v.descend h ht a z c m t l w p).2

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


variable {Γ : Comparisons R} (v : r.Invariant Γ) (g : Γ.Generated)



open Dimension

example (l : FixedBoundary Γ Z) : ∃ k, FixedExtension Γ ∅ k Z :=
  FixedExtension.of_boundary l

include g b in
example (p : Γ.Fixed Z) (w : Respects R K Z) (l : FixedExtension Γ W n K) :
    FixedExtension (Γ.carry π) (π.val.base ⁻¹' (W ∪ Z)) n (π.val.base ⁻¹' (K ∪ Z)) :=
  l.next g b p w

include g in
example (c : Contact h A n M) (u : EquivariantMaximal d)
    (z : FixedBoundary Γ Z) (p : Γ.Keeps A) (t : Γ.Keeps M)
    (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    EquivariantResolution Γ Z A (n+1) K :=
  c.invariant_boundary u z g p t hd hc

include g in
example (c : Contact h A n M) (z : FixedBoundary Γ Z) (p : Γ.Keeps A) (t : Γ.Keeps M)
    (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K) :
    EquivariantResolution Γ Z A (n+1) K := by
  apply c.invariant_boundary (d := 1) _ z g p t _ hc
  · rw [show ((1 : ℕ) : Dimension.Value) = 1 by simp]
    exact equivariant_one
  simpa using hd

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


variable {Γ : Comparisons R} (v : r.Invariant Γ) (g : Γ.Generated)



open Dimension


example (a : Γ.Keeps A) : Γ.Fixed (Higher A n) := a.higher n

example : EquivariantMaximal 2 := equivariant_two

include g in
example (z : FixedBoundary Γ Z) (l : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ 2)
    (hc : IsCompact K) (hn : 0 < n) (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    EquivariantResolution Γ Z A n K := equivariant_surface z g l hd hc hn a

include g in
example (c : Contact h A n M) (z : FixedBoundary Γ Z)
    (p : Γ.Keeps A) (t : Γ.Keeps M) (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) :
    EquivariantResolution Γ Z A (n+1) K := c.invariant_three z g p t hd hc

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


variable {Γ : Comparisons R} (v : r.Invariant Γ) (g : Γ.Generated)



open Dimension

variable {f₀ : M.ideal.object ⟶ S} {W₀ : Set S.space} {Γ₀ : Comparisons S}

example [LocallyRingedSpace.IsOpenImmersion f₀.val] (p : Linked Γ M Γ₀ f₀)
    (a : Γ.Keeps M) (w : Γ₀.Fixed W₀) : Γ.Fixed (centerImage M f₀ W₀) :=
  p.fixed a w

example (a : Γ.Keeps M) (b : Γ.Keeps C) (w : Γ.Labels ℱ) :
    Linked Γ M (Comparisons.matching (C.pull M.ideal.inclusionMap)
      (inverse M.ideal.inclusionMap ℱ)) (𝟙 _) := Linked.initial a b w

include g in
example (c : CoefficientTransform A n M C) (z : Boundary (augmented M.ideal.support ℱ))
    (w : EquivariantMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (p : Γ.Keeps M) (q : Γ.Keeps C) (l : Γ.Labels ℱ) :
    EquivariantResolution Γ (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K :=
  c.invariant_step z w hd hc g p q l

include g in
example (c : Contact h A n M) (z : Boundary (augmented M.ideal.support ℱ))
    (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K)
    (p : Γ.Keeps M) (q : Γ.Keeps A) (l : Γ.Labels ℱ) :
    EquivariantResolution Γ (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K :=
  c.invariant_surface z hd hc g p q l

end
end Example4
