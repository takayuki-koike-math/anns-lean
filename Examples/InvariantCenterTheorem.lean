import ANNS.ChapterIII.InvariantCenterTheorem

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


variable {Γ : Comparisons R} (v : r.Invariant Γ) (g : Γ.Generated)


example (u : EquivariantResolution Γ Z A n K) : AdaptedResolution Z A n K :=
  u.adapted

example (u : EquivariantResolution Γ Z A n K) (e : Equivalent A n B m) :
    EquivariantResolution Γ Z B m K := u.congr e

include g h in
example (u : EquivariantResolution Γ Z A n K) (z : FixedBoundary Γ Z) (hc : IsCompact K)
    (d : Dominates A n B m) (w : EquivariantResolution.Continue Γ h Z A n B m K) :
    EquivariantResolution Γ Z B m K := u.bind h g z hc d w

include v g h in
example : (Γ.carry π).Keeps (r.exceptionalProduct h) :=
  v.exceptional g h

example (a : Γ.Keeps A) (b : Γ.Keeps B) : Γ.Keeps (A.mix n B m) := a.mix b n m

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


variable {Γ : Comparisons R} (v : r.Invariant Γ) (g : Γ.Generated)



open Dimension

include g in
example (t : Boundary ℱ) (l : Γ.Labels ℱ) (u : ι → ℕ) (hn : 0 < n) :
    EquivariantResolution Γ (selected ℱ Finset.univ) (Threshold.single t u) n K :=
  Threshold.invariant_monomial t u hn Subset.rfl g l

include g in
example (z : FixedBoundary Γ Z) (l : Γ.Keeps M) (p : Modules.Invertible M.ideal.asModule)
    (w : M.ideal.support ⊆ Z) (hc : IsCompact K) (hn : 0 < n) :
    EquivariantResolution Γ Z M n K :=
  EquivariantResolution.supported z g p w l hc hn

example (d : ℕ) (w : EquivariantMaximal d) : AdaptedMaximal d :=
  EquivariantMaximal.adapted w

include g in
example (z : FixedBoundary Γ Z) (l : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ 1)
    (hc : IsCompact K) (hn : 0 < n) (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    EquivariantResolution Γ Z A n K :=
  EquivariantMaximal.marked (δ := 1) equivariant_one g z l hd hc hn a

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



variable {σ : Type} [Fintype σ] {𝒟 : σ → Set R.space}
    (b : Boundary ℱ) (d₁ : Boundary 𝒟) (e : selected ℱ Finset.univ = selected 𝒟 Finset.univ)

include b d₁ e in
example (x : R.space) : Nonempty (through ℱ x ≃ through 𝒟 x) := by
  obtain ⟨f,_⟩ := branch_equiv b d₁ e x
  exact ⟨f⟩

example (l : Γ.Labels ℱ) (a : Γ.Keeps A) : Γ.Labels (layers ℱ A n) :=
  l.layers a n

include b d₁ e in
example (u : σ → ℕ) (h : ∀ j, u j ≤ n) (a : A = Threshold.single d₁ u) :
    ∃ t : Boundary (layers ℱ A n), A = Threshold.single t (fun j => j.2.val) := by
  obtain ⟨t,_,w⟩ := layers_display b d₁ e u h a
  exact ⟨t,w⟩

include g in
example (z : FixedBoundary Γ Z)
    (p : Modules.Invertible M.ideal.asModule) (v : M.ideal.support ⊆ Z)
    (l : Γ.Keeps M) (hc : IsCompact K) :
    ∃ (U : Opens R.space) (ι : Type) (_ : Fintype ι) (D : ι → Set (R.restrict U).space)
      (t : Boundary D) (u : ι → ℕ), K ⊆ U ∧
      (Γ.carry (inclusion R U)).Labels D ∧ M.pull (inclusion R U) = Threshold.single t u := by
  obtain ⟨U,ι,s,D,t,u,hU,w,_,f⟩ := z.display g p v l hc
  exact ⟨U,ι,s,D,t,u,hU,w,f⟩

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


variable {P : Marked.FiniteIdeal S} {𝒢 : ι → Set S.space}
    {h₁ : M.ideal.object ⟶ S} {h₂ : H₁.ideal.object ⟶ S} {W₁ : Set S.space}

example (c : EquationChange A C B M H₁ ℱ x) (s : SliceChange c)
    (d : CoefficientChart C M ℱ P 𝒢 h₁) (d' : CoefficientChart C H₁ ℱ P 𝒢 h₂) :
    (Comparisons.matching P 𝒢).relates (s.left ≫ h₁) (s.right ≫ h₂) :=
  s.matching d d'

example [LocallyRingedSpace.IsOpenImmersion h₁.val] (u : CoefficientTransform A n M C)
    (e : C.pull M.ideal.inclusionMap = P.pull h₁)
    (w : W₁ ⊆ locus P.ideal (factorial (n+1))) :
    centerImage M h₁ W₁ ⊆ locus A.ideal (n+1) :=
  u.image_center e w

example (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (i : CoefficientChart ((A.homogenize h n).coefficient h n) M ℱ P 𝒢 h₁)
    (j : CoefficientChart ((A.homogenize h n).coefficient h n) H₁ ℱ P 𝒢 h₂)
    (c : (Comparisons.matching P 𝒢).Fixed W₁)
    (w₀ : W₁ ⊆ locus P.ideal (factorial (n+1))) :
    centerImage M h₁ W₁ = centerImage H₁ h₂ W₁ :=
  v.same_initial w b b' i j c w₀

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

include v g h in
example (a : Γ.Keeps A) (u : r.Follow A n D) : (Γ.carry π).Keeps D :=
  v.keeps g h a u

include v g h in
example (a : Γ.Labels ℱ) : (Γ.carry π).Labels (r.family ℱ) :=
  v.labels g h a

include g h b in
example (a : Γ.Fixed Z) : (Γ.carry π).Generated :=
  g.blow h b a

include h in
example (a : r.Invariant (Comparisons.matching A ℱ)) (u : r.Follow A n D) :
    ((Comparisons.matching A ℱ).carry π).Keeps D ∧
    ((Comparisons.matching A ℱ).carry π).Labels (r.family ℱ) :=
  ⟨a.keeps (Comparisons.generated_matching A ℱ) h (Comparisons.keeps_matching A ℱ) u,
    a.labels (Comparisons.generated_matching A ℱ) h (Comparisons.labels_matching A ℱ)⟩

end
end Example4
