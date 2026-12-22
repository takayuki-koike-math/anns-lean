import ANNS.ChapterIII.ContactTransportTheorem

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


open Monomial ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
attribute [local instance] Marked.Matching.lOpen Marked.Matching.rOpen
variable {ι : Type} [Finite ι] {ℱ : ι → Set R.space} {H₁ : Marked.FiniteIdeal R}

variable (c : Contact h A n M) (c' : Contact h A n H₁)
    (u : Boundary (augmented M.ideal.support ℱ))
    (v : Boundary (augmented H₁.ideal.support ℱ))
    (p : x ∈ locus A.ideal (n+1))

include c c' u v p in
example : Nonempty (SharedParameters ℱ M H₁ x) := by
  rw [Nat.add_comm] at p
  exact shared_parameters u v c.toSimpleEquation c'.toSimpleEquation (c.subset p) (c'.subset p)

include c c' u v p in
example : Nonempty (EquationChange (A.homogenize h n) ((A.homogenize h n).coefficient h n)
    (A.derived h n) M H₁ ℱ x) :=
  c.change c' u v p

variable (q : EquationChange A C B M H₁ ℱ x)

example : M.pull q.left = H₁.pull q.right := q.equation

example : C.pull q.left = C.pull q.right := q.coeff

example : inverse q.left ℱ = inverse q.right ℱ := q.labels

example (t : Z ⊆ B.ideal.support) : q.left.val.base ⁻¹' Z = q.right.val.base ⁻¹' Z :=
  q.same_preimage t

example (t : Z ⊆ B.ideal.support) :
    Set.EqOn q.left.val.base q.right.val.base (q.right.val.base ⁻¹' Z) :=
  q.equal_on t

example : AgreeOn q.left q.right (B.pull q.right) := q.fixed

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
variable (c : CoefficientTransform A n M C)
variable {V : Set M.ideal.object.space}
variable {q : L ⟶ M.ideal.object} {P : Marked.FiniteIdeal L} {t : Marked.Route q k}

open Dimension
variable (hc : IsCompact K)

open Monomial Marked.Threshold 
open scoped Classical
variable {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (v : Boundary ℱ) (u : ι → ℕ)
    (hn : 0 < n) (hm : 0 < m)
variable {g : IsComplexManifold R}
variable {σ : Type} [Fintype σ] {ℰ : σ → Set T.space} (w : Boundary ℰ) (e : σ → ℕ)
open Components
variable {δ : Dimension.Value} (w₀ : MaximalCase δ) (hd : ∀ x, localDim R x ≤ δ)

open Crossings
variable {W₁ : Set R.space}

variable (hd₂ : ∀ x, localDim R x ≤ 2) (z : Simple R Z)
variable (a₀ : MaximalOrder A.ideal n) (j : S ⟶ R)
variable [LocallyRingedSpace.IsOpenImmersion j.val]

open scoped Topology

variable (hd₃ : ∀ x, localDim R x ≤ 3)

variable {Λ : List (Marked.FiniteIdeal R)} (a₁ : SimpleEquation M)
    (u₁ : SmoothFlag Λ) (hl : Λ ≠ []) (he : ∀ U ∈ Λ, SimpleEquation U)
    (hf : ∀ x, localDim R x ≤ ↑(2+Λ.length))


open IdentityGluing
variable (hs : locus A.ideal n ⊆ range j.val.base) {q' : L ⟶ S}
    {t' : Marked.Route q' k} {H : Marked.FiniteIdeal L}

variable {Q : Set R.space} (hq : IsCompact Q)
    (wf : MaximalOrder A.ideal (n+1)) (vf : (locus A.ideal (n+1)).Finite)
    (hdf : ∀ x ∈ locus A.ideal (n+1), localDim R x ≤ 3)

variable (u : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest h A n x)
   (v₀ : ∀ x ∈ locus A.ideal (n+1), RankTest h A n x)
   (y₀ : x ∈ locus A.ideal (n+1))

variable (aa : PointTail A n) (red : ContactReduction A n)
    (a₂ : ContactChart A n M C)

variable (ur : AdaptedResolution Z A n K) (zl : Labelled R Z)
    (inv : Modules.Invertible M.ideal.asModule) (sub : M.ideal.support ⊆ Z)
    (ls : selected ℱ Finset.univ ⊆ Z)


variable (c₇ : Contact h A n M) (hz₇ : Smooth R Z)

include h in
example : Equivalent (A.homogenize h n) (n+1) A (n+1) := A.homogenize_equiv h n

include h in
example : (A.homogenize h n).derived h n = A.derived h n := A.homogenize_last h n

include h in
example : (A.homogenize h n).homogenize h n = A.homogenize h n := A.homogenize_twice h n

include h in
example (hj : k ≤ n) :
    (A.homogenize h n).derived h k * A.derived h n ^ k ≤ A.homogenize h n :=
  A.homogenize_absorb h n k hj

include c₇ in
example : CoefficientTransform (A.homogenize h n) n M ((A.homogenize h n).coefficient h n) :=
  c₇.homogenized

include h hz₇ in
example : AlongCenter (A.homogenize h n).ideal Z (n+1) ↔ AlongCenter A.ideal Z (n+1) :=
  A.homogenize_along h hz₇ n

include h in
example : AdaptedResolution Z (A.homogenize h n) (n+1) K ↔ AdaptedResolution Z A (n+1) K :=
  A.homogenize_adapted h n Z K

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

include h ht in
example (e : CongruentAt φ ψ y (D.atPoint y)) :
    ∀ᶠ z in 𝓝 y, z ∈ D.ideal.support → CongruentAt φ ψ z (D.atPoint z) :=
  e.propagate h ht

include h ht in
example (e : CongruentAt φ ψ y (D.atPoint y)) :
    ∃ U : Opens T.space, y ∈ U ∧
      AgreeOn (inclusion T U ≫ φ) (inclusion T U ≫ ψ) (D.pull (inclusion T U)) :=
  e.around h ht

example (e : AgreeOn φ ψ D) (v : D ≤ E) : AgreeOn ψ φ E :=
  e.symm.mono v

example (e : AgreeOn φ ψ D) : AgreeOn (ρ ≫ φ) (ρ ≫ ψ) (D.pull ρ) :=
  e.restrict ρ

example (e : AgreeOn φ ψ D) : D ⊔ A.pull φ = D ⊔ A.pull ψ := e.pull_sup A

example (e : AgreeOn φ ψ D) (a : φ.val.base ⁻¹' W ⊆ D.ideal.support)
    (a' : ψ.val.base ⁻¹' W ⊆ D.ideal.support) :
    φ.val.base ⁻¹' W = ψ.val.base ⁻¹' W :=
  e.same_inverse a a'

example [LocallyRingedSpace.IsOpenImmersion φ.val] [LocallyRingedSpace.IsOpenImmersion ψ.val]
    (e : AgreeOn φ ψ ((A.derived h n).pull ψ))
    (v : (A.derived h n).pull φ = (A.derived h n).pull ψ) :
    (A.homogenize h n).pull φ = (A.homogenize h n).pull ψ :=
  e.homogenize A h n v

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


open Monomial ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
attribute [local instance] Marked.Matching.lOpen Marked.Matching.rOpen
variable {ι : Type} [Finite ι] {ℱ : ι → Set R.space} {H₁ : Marked.FiniteIdeal R}
    {s t : Fin (n+1) → LocalRing R x} (c : Marked.Matching s t)
    (d₀ : ModeledAt R x (n+1)) (u : maximalIdeal (LocalRing R x) = Ideal.span (range s))
    (v : maximalIdeal (LocalRing R x) = Ideal.span (range t))

include h d₀ u v in
example : Nonempty (Marked.Matching s t) := match_parameters h d₀ u v

include h u in
example (w : ∀ j, t j - s j ∈ A.atPoint x) :
    CongruentAt c.left c.right c.center ((A.pull c.right).atPoint c.center) :=
  c.congruent h u A w

example (i : Fin (n+1)) (a : M.atPoint x = Ideal.span {s i})
    (a' : H₁.atPoint x = Ideal.span {t i}) :
    (M.pull c.left).atPoint c.center = (H₁.pull c.right).atPoint c.center :=
  c.principal M H₁ i a a'

include h u in
example (w : ∀ j, t j - s j ∈ (A.derived h m).atPoint x) :
    ((A.homogenize h m).pull c.left).atPoint c.center =
      ((A.homogenize h m).pull c.right).atPoint c.center :=
  (c.congruent h u _ w).homogenize A h m

example (v₁ : Boundary ℱ) (e : ∀ i : through ℱ x, ∃ j, s j = t j ∧
    (vanishing R (ℱ i.val)).atPoint x = Ideal.span {s j}) (l : ι) :
    ∀ᶠ z in 𝓝 c.center, ((Labels.idealOf v₁ l).pull c.left).atPoint z =
      ((Labels.idealOf v₁ l).pull c.right).atPoint z :=
  Marked.FiniteIdeal.equal_near (c.labels v₁ e l)

end
end Example3

section Example4
open Set IsLocalRing
open scoped Classical
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Marked SurfaceDescent.Curve Marked.Taylor
set_option autoImplicit false
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
    {α : ℂ →+* A} {ι : Type} [Fintype ι]
    (w : Frame α (maximalIdeal A) ι) (f g : A →+* B)
    (c : Coeff α) (e : ∀ z, f (α z) = g (α z))
    (u : ∀ i, g (w.coord i) ∈ maximalIdeal B)
    {J L : Ideal B} {D : Ideal A} (v : ∀ i, offset w f g i ∈ J)
    (a : A) (n : ℕ)

include c e u v in
example : f a - g a ∈ J := congruent f g w c e u v a

include c e u v in
example : f a - ∑ j ∈ Finset.range n, term w f g j a ∈ J ^ n :=
  formula f g w c e u v n a

include v in
example (h : a ∈ D) : term w f g n a ∈ Ideal.map g (jet α D n) * J ^ n :=
  term_ideal w f g h v n

include c e u v n in
example (h : J ^ n ≤ L) (b : ∀ i < n, Ideal.map g (jet α D i) * J ^ i ≤ L) :
    Ideal.map f D ≤ L := Taylor.map_le f g w c e u v n h b

variable [IsNoetherianRing A] (hf : Function.Surjective f) (hg : Function.Bijective g)

include hf hg in
example (t : Ideal.map f D ≤ Ideal.map g D) : Ideal.map f D = Ideal.map g D :=
  equal_of_inclusion f g hf hg D t

include c e v hf hg in
example (h : J ^ n ≤ Ideal.map g D)
    (b : ∀ i < n, Ideal.map g (jet α D i) * J ^ i ≤ Ideal.map g D) :
    Ideal.map f D = Ideal.map g D := Taylor.map_eq f g w hf hg c e v D n h b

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

example (a : φ.val.base y = x) (b : ψ.val.base y = x) (s : ι → LocalRing R x)
    (g : IsComplexManifold T)
    (u : maximalIdeal (LocalRing R x) = Ideal.span (Set.range s))
    (w : ∀ i, pointMap φ y a (s i) - pointMap ψ y b (s i) ∈ Q) :
    CongruentAt φ ψ y Q := CongruentAt.parameters g a b s u w

example (a : ρ.val.base z = y) (e : CongruentAt φ ψ y Q) :
    CongruentAt (ρ ≫ φ) (ρ ≫ ψ) z (Ideal.map (pointMap ρ z a) Q) :=
  e.precomp ρ z a

example (e : CongruentAt φ ψ y Q) (f : CongruentAt ψ χ y Q) :
    CongruentAt χ φ y Q := (e.trans f).symm

variable [LocallyRingedSpace.IsOpenImmersion φ.val]
    [LocallyRingedSpace.IsOpenImmersion ψ.val]

include h in
example : (A.homogenize h n).ideal.support = locus A.ideal (n+1) :=
  A.homogenize_support h n

example (e : CongruentAt φ ψ y (((A.derived h n).pull ψ).atPoint y)) :
    ((A.homogenize h n).pull φ).atPoint y = ((A.homogenize h n).pull ψ).atPoint y :=
  e.homogenize A h n

example (e : CongruentAt φ ψ y (((A.derived h n).pull ψ).atPoint y)) :
    ∃ U : Opens T.space, y ∈ U ∧
      ((A.homogenize h n).coefficient h n).pull (inclusion T U ≫ φ) =
        ((A.homogenize h n).coefficient h n).pull (inclusion T U ≫ ψ) := by
  obtain ⟨U,u,_,_,a⟩ := e.near A h n
  exact ⟨U,u,a⟩

example (a : φ.val.base ⁻¹' locus A.ideal (n+1) = ψ.val.base ⁻¹' locus A.ideal (n+1))
    (e : ∀ y, ψ.val.base y ∈ locus A.ideal (n+1) →
      CongruentAt φ ψ y (((A.derived h n).pull ψ).atPoint y)) :
    (A.homogenize h n).pull φ = (A.homogenize h n).pull ψ :=
  A.homogenize_pull h n a e

end
end Example5
