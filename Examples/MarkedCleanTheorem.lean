import ANNS.ChapterIII.MarkedCleanTheorem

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

example (p : r.Unrestricted) (a : r.Follow A n D)
    (w : Clean (r.manifold g) (r.boundary g Z) D n (π.val.base ⁻¹' K) d) :
    Clean g Z A n K (k+d) :=
  w.prepend p a

example (p : r.Unrestricted) (a : r.Follow A n D)
    (w : CleanNear (r.manifold g) (r.boundary g Z) D n (π.val.base ⁻¹' K)) :
    CleanNear g Z A n K :=
  w.prepend p a

example (a : Marked.Threshold.Compatible r v w) :
    Simple T (r.boundary v.manifold (selected ℱ Finset.univ)) :=
  a.simple

include hc in
example (t : Clean v.manifold Z A n K k) (e : selected ℱ Finset.univ ⊆ Z) :
    ∃ U : Opens R.space, K ⊆ U ∧
      Marked.Threshold.Resolves (v.restrict (inclusion R U)) (A.pull (inclusion R U)) n univ k :=
  of_clean v hc t e

include hc in
example : Marked.Threshold.Near v A n K ↔
    CleanNear v.manifold (selected ℱ Finset.univ) A n K :=
  geometric_iff v hc

example : CleanMaximal δ ↔ MaximalCase δ := clean_maximal_iff _

include h hd hc in
example (w : CleanMaximal δ) (hi : I.IsCoherent) (hz : NonzeroOnComponents I) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  w.theorem_2_71 h hd hi hz hc

include h hn in
example (a : MaximalOrder A.ideal n) (b : ∀ x, localDim R x ≤ 1) (z : Hypersurface R Z) :
    Clean h Z A n univ 1 :=
  a.curve_one h b z hn

example : CleanMaximal 1 := clean_one

example : MaximalCase 1 := CleanMaximal.labelled clean_one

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

open Marked.Divisorial Monomial 
open scoped Classical
variable {L₁ L₂ : Weil.Divisor R} {ι : Type} [Fintype ι]
    {d₀ : ι ↪ Weil.Component R} {g : IsComplexManifold R}

include h in
example (e : Modules.Invertible A.ideal.asModule) :
    ∃ L₁, Describes h A L₁ := describes h e

example (a : Describes g A L₁) (b : Describes g B L₂)
    (e : ∀ P : Weil.Component R, x ∈ P.val → L₁.val P ≤ L₂.val P) :
    B.atPoint x ≤ A.atPoint x :=
  a.le b e

example (a : Describes g A L₁) (b : Describes g B L₂)
    (e : ∀ P : Weil.Component R, x ∈ P.val → L₁.val P = L₂.val P) :
    A.atPoint x = B.atPoint x := a.stalk b e

example (P : Weil.Component R) :
    Describes g (primeIdeal g P) (Principal.single P) := prime_describes _ _

example (a : Describes g A L₁) (b : Describes g B L₂) :
    Describes g ((A ^ n) * B) (n • L₁ + L₂) := (a.pow n).mul b

example (a : Describes g A L₁) (e : Weil.through L₁ x ⊆ range d₀) :
    A.atPoint x = term (labels d₀) x (fun i => (L₁.val (d₀ i)).toNat) :=
  Marked.Divisorial.expand a _ e

include hc in
example (z : Hypersurface R Z) :
    ∃ (U : Opens R.space) (ι : Type) (_ : Fintype ι) (c : ι ↪ Weil.Component R),
      K ⊆ U ∧ Marked.Divisorial.Covers c Z U :=
  window z hc

example (e : Marked.Divisorial.Covers d₀ Z K) (z : Hypersurface R Z)
    (a : Modules.Invertible A.ideal.asModule) (t : A.ideal.support ⊆ Z) :
    ∃ u, ∀ x ∈ K, A.atPoint x = term (labels d₀) x u :=
  e.expand z a t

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
variable (c : CoefficientTransform A n M C)
variable {V : Set M.ideal.object.space}
variable {q : L ⟶ M.ideal.object} {P : Marked.FiniteIdeal L} {t : Marked.Route q k}

open Dimension
variable (hc : IsCompact K)

open Marked.Divisorial Monomial 
open scoped Classical
variable {L₁ L₂ : Weil.Divisor R} {ι : Type} [Fintype ι]
    {d₀ : ι ↪ Weil.Component R} {g : IsComplexManifold R}

open Crossings

example (z : Simple R Z) (b : ∀ j, (d₀ j).val ⊆ Z) :
    Boundary (labels d₀) := Marked.Divisorial.boundary z _ b

example (z : Simple R Z) (b : ∀ j, (d₀ j).val ⊆ Z) :
    Nonempty (Axes (labels d₀) x) :=
  (Marked.Divisorial.boundary z _ b).charts x

example (v : Marked.Divisorial.Covers d₀ Z K) (z : Hypersurface R Z)
    (x : R.space) (hx : x ∈ K) :
    x ∈ selected (labels d₀) Finset.univ ↔ x ∈ Z :=
  v.selected_eq z x hx

example (v : Marked.Divisorial.Covers d₀ Z K) (z : Simple R Z)
    (a : Modules.Invertible A.ideal.asModule) (b : A.ideal.support ⊆ Z) :
    ∃ u, ∀ {T : LocRingSpC} (j : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val],
      range j.val.base ⊆ K →
      A.pull j = Marked.Threshold.single ((Marked.Divisorial.boundary z d₀ v.contained).restrict j) u :=
  v.display z a b

include hc in
example (z : Simple R Z) :
    ∃ (U : Opens R.space) (ι : Type) (_ : Fintype ι) (D : ι → Set (R.restrict U).space)
      (b : Boundary D), K ⊆ U ∧
      selected D Finset.univ = (inclusion R U).val.base ⁻¹' Z ∧
      ∀ A : Marked.FiniteIdeal R, Modules.Invertible A.ideal.asModule → A.ideal.support ⊆ Z →
        ∃ u, A.pull (inclusion R U) = Marked.Threshold.single b u :=
  Marked.Divisorial.simultaneous z hc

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

example (f : r.Follow A n D) : A.pull π = r.exceptionalProduct g ^ n * D := f.total g

include h in
example (f : r.Follow A m D) (a : n ≤ m) :
    r.Follow A n (r.exceptionalProduct h ^ (m-n) * D) :=
  f.decrease h a

include h in
example (f : r.Follow B m E) (a : n ≤ m) (u : r.Follow (M*B) n D) :
    D = M.pull π * r.exceptionalProduct h ^ (m-n) * E :=
  f.factor_lower h a u

include h hn in
example (v : n ≤ m) : Marked.Equivalent ((M*B).mix n B m) (n*m) B m :=
  lower_companion h hn v M B

example (a : ResidualBound (M*B) n B m) (v : n ≤ m) : MaximalOrder B.ideal m :=
  a.lower_maximal v

include h hn hm in
example (a : ResidualBound (M*B) (n+m) B m) :
    MaximalOrder (M.mix n B m).ideal (n*m) :=
  a.higher_maximal h hn hm

example (a : r.Ends A 1 ∅) : A.pull π = r.exceptionalProduct g :=
  a.total_one g

example (a : r.Ends A 1 ∅) (p : r.Unrestricted) (z : Dense A.ideal.supportᶜ)
    (t : r.exceptionalProduct g = Marked.Threshold.single w e) :
    LogResolution A.ideal π :=
  a.monomial_log g p z t

example (a : r.Ends A 1 ∅) (p : r.Unrestricted) (z : Dense A.ideal.supportᶜ)
    (t : r.exceptionalProduct g = Marked.Threshold.single w e) :
    ∃! F : Cartier.Divisor T,
        (∃ he : Effective F, extendIdeal π A.ideal = Twist.ideal he) ∧
        Crossings.HasSNC (toWeil (a.monomial_log g p z t).smooth F) :=
  (a.monomial_log g p z t).formula_168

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
variable {p : ι → ℕ}

include v in
example {C : Finset ι} (a : C ⊆ Marked.Threshold.active ℱ x) :
    ∃ y, Marked.Threshold.active ℱ y = C :=
  subface v x C a

example (a : Marked.Threshold.single v u = Marked.Threshold.single v p * M) :
    M = Marked.Threshold.single v (u-p) :=
  Marked.Threshold.quotient a

example : Marked.Threshold.single v u ≤ Marked.Threshold.single v p ↔
    ∀ i, (ℱ i).Nonempty → p i ≤ u i :=
  Marked.Threshold.le_iff

example (a : Marked.Threshold.Compatible r v w)
    (t : r.Follow (Marked.Threshold.single v u) m D) :
    ∃ e, D = Marked.Threshold.single w e :=
  a.controlled t

example (a : Marked.Threshold.Compatible r v w)
    (z : ResidualBound (Marked.Threshold.single v u * B) n B m)
    (t : r.Follow (Marked.Threshold.single v u * B) n D) (s : r.Follow B m E) :
    ∃ e, D = Marked.Threshold.single w e * E :=
  a.factor z t s

include hn in
example : ∃ k, Marked.Threshold.Resolves v (Marked.Threshold.single v u) n univ k :=
  Marked.Threshold.monomial v u hn

include hn in
example (a : ResidualBound A n B 0) (e : A = Marked.Threshold.single v u * B) :
    ∃ k, Marked.Threshold.Resolves v A n univ k :=
  residual_zero a e hn

example (a : Marked.Threshold.Resolves v A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧
      Marked.Threshold.Resolves (v.restrict (inclusion R U)) (A.pull (inclusion R U)) n univ k :=
  a.on_open

example (a : Marked.Threshold.Resolves v A 1 univ k) (d : Dense A.ideal.supportᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π A.ideal.support k ∧ LogResolution A.ideal π :=
  a.log d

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

example (p : r.Unrestricted) (t : r.Follow A n D) (b : Marked.Threshold.Compatible r v w)
    (a : Marked.Threshold.Near w D n (π.val.base ⁻¹' K)) : Marked.Threshold.Near v A n K :=
  a.prepend p t b

include w₀ in
example : ResidualCase δ d := w₀.residual d

include w₀ hd hc hn in
example (z : ResidualBound A n B d) (e : A = Marked.Threshold.single v u * B) :
    Marked.Threshold.Near v A n K :=
  w₀.residual d v hd hc hn z e

include w₀ hd hc hn in
example (z : ∀ x ∈ K, A.atPoint x ≠ ⊥) : Marked.Threshold.Near v A n K :=
  w₀.near v hd hc hn z

include w₀ hd hc hn in
example (z : Dense A.ideal.supportᶜ) : Marked.Threshold.Near v A n K :=
  w₀.dense v hd hc hn z

include h hc in
example : ∃ (n : ℕ) (U : Opens R.space), K ⊆ U ∧ ∀ y, localDim (R.restrict U) y ≤ n :=
  compact_dimension h hc

example (e : ∀ d : ℕ, MaximalCase d) : MaximalCase ⊤ :=
  MaximalCase.all_dimensions e

include h hc in
example (w : ∀ d : ℕ, MaximalCase d) (hi : I.IsCoherent) (hz : NonzeroOnComponents I) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          Crossings.HasSNC (toWeil a.smooth E) :=
  MaximalCase.theorem_2_71 (δ := ⊤) (MaximalCase.all_dimensions w) h (fun _ => le_top) hi hz hc

end
end Example5

section Example6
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

include h hn hm in
example (e : ResidualBound A n B m) : MaximalOrder (A.mix n B m).ideal (n*m) :=
  e.maximal h hn hm

include h in
example (e : ResidualBound A n B m) (f : r.Follow A n D) (g : r.Follow B m E) :
    ResidualBound D n E m := e.follow h f g

include h hn in
example (f : r.Ends (A.mix n B (m+1)) (n*(m+1)) ∅) :
    ∃ D E, r.Follow A n D ∧ r.Follow B (m+1) E ∧ ResidualBound D n E m :=
  f.residual h hn

include v hn in
example (a : ResidualBound A n B 0) (e : A = Marked.Threshold.single v u * B) :
    ∃ k, ClearsWith v A n univ k :=
  a.finish e hn

include h in
example (e : ResidualBound (M*B) n B m) (f : r.Follow (M*B) n D) (g : r.Follow B m E)
    (w : m ≤ n) : ∃ N, r.Follow M (n-m) N ∧ D=N*E :=
  e.split_le h f g w

include h hn hm in
example (a : ResidualBound (M*B) (n+m) B m) :
    Marked.Equivalent ((M*B).mix (n+m) B m) ((n+m)*m) (M.mix n B m) (n*m) :=
  a.companion h hn hm

include h hn in
example (a : ResidualBound (M*B) n B n) :
    Marked.Equivalent ((M*B).mix n B n) (n*n) B n :=
  a.equal_mark h hn

include h hn hc in
example (a : ResidualBound A n B (m+1)) (hd : ∀ x, localDim R x ≤ 2) :
    ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
      ResidualStep (A.pull (inclusion R U)) n (B.pull (inclusion R U)) m k :=
  a.surface_step h hd hn hc

end
end Example6

section Example7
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

include h in
example (u : Smooth R Z) (e : PureCodim R Z 1) :
    ∃ M : Marked.FiniteIdeal R, SimpleEquation M ∧ M.ideal.support = Z :=
  simple_support h u e

include h a₀ hn in
example (u : SimpleEquation M) (e : M.ideal.support = locus A.ideal n) :
    Equivalent A n M 1 := simple_equiv h a₀ hn u e

include h in
example (e : Equivalent A n B m) (t : CleanNear h Z A n K) : CleanNear h Z B m K :=
  t.congr e

include h in
example (u : SimpleEquation M) (b : AnalyticSubset R Z) :
    ∃ (F : Set R.space) (f : Stage (𝟙 R) F) (a : AlongCenter M.ideal F 1),
      F ⊆ Z ∧ SimpleEquation (M.up f a) ∧
      (M.up f a).ideal.support = closure (M.ideal.support \ Z) :=
  u.remove_common h b

include h in
example (u : SimpleEquation M) (s : Simple R (M.ideal.support ∪ Z)) :
    Clean h Z M 1 univ 1 := u.clear h s

include h hd₂ z hc in
example (u : SimpleEquation M) (e : M.ideal.support ⊆ closure (M.ideal.support \ Z)) :
    SurfacePair R M.ideal.support Z (K ∩ (M.ideal.support ∩ Z)) :=
  u.pair h hd₂ z hc e

example : CleanHypersurfaces 2 := clean_surfaces
example : CleanMaximal 2 := clean_two

include z hd₂ hc hn in
example (e : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    CleanNear z.1.1.1 Z A n K := clean_surface z hd₂ hc hn e

include v hd₂ hc hn in
example (e : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    Near v A n K :=
  MaximalCase.near (δ := 2) (CleanMaximal.labelled clean_two) v hd₂ hc hn e

include h hd₂ hc in
example (hi : I.IsCoherent) (ha : NonzeroOnComponents I) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (b : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil b.smooth E) :=
  CleanMaximal.theorem_2_71 (δ := 2) clean_two h hd₂ hi ha hc

end
end Example7

section Example8
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped Topology ENat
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

include h hd₂ hn a₀ in
example : FullRegular A n := FullRegular.surface h hd₂ hn a₀

include h hd₂ hn a₀ in
example (v : FullBound A n K k) :
    FullBound (A.pull j) n (j.val.base ⁻¹' K) k :=
  v.pull h (a₀.dense h A.finite) hn (FullRegular.surface h hd₂ hn a₀) j

include h hd₂ hn a₀ b in
example (u : AlongCenter A.ideal Z n) (v : FullBound A n {x} (k+1))
    (e : locus A.ideal n =ᶠ[𝓝 x] Z) :
    FullBound (A.up b u) n (π.val.base ⁻¹' {x}) k :=
  FullBound.step_at h (a₀.dense h A.finite) hn (FullRegular.surface h hd₂ hn a₀) v b u e

include h hd₂ hn a₀ b in
example (u : AlongCenter A.ideal Z n) (v : FullBound A n K k) (e : K ⊆ Zᶜ) :
    FullBound (A.up b u) n (π.val.base ⁻¹' K) k :=
  v.away h (a₀.dense h A.finite) hn (FullRegular.surface h hd₂ hn a₀) b u e

include h in
example (w : Smooth R Z) : IsClosed (higher R Z) := higher_closed h w

include h hd₂ hc in
example (w : Smooth R Z) (e : Dense Zᶜ) : (K ∩ higher R Z).Finite :=
  higher_finite h w hd₂ e hc

include h hd₂ in
example (w : Smooth R Z) (e : Dense Zᶜ) (hx : x ∈ higher R Z) :
    h.chart.dimension x = 2 ∧ Z =ᶠ[𝓝 x] ({x} : Set R.space) :=
  higher_point h w (hd₂ x) e hx

include b in
example (u : AlongCenter A.ideal Z n) (hy : π.val.base y ∉ Z) :
    y ∈ Higher (A.up b u) n ↔ π.val.base y ∈ Higher A n :=
  higher_away b u hy

include h hd₂ z hc hn a₀ in
example : DivisorialOver h Z A n K :=
  MaximalOrder.surface_divisorial h hd₂ z hc hn a₀

end
end Example8
