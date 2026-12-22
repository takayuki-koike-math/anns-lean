import ANNS.ChapterIII.LocalBranchResolution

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

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}


open Monomial.Separation Reduction LocalCoordinates
open scoped Classical
variable {A : Finset ι} {i j : ι}

open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {c : T ⟶ R} {d : ℕ}

open Depth Branches
variable {p : (unionSpace D A).space}

example (h : IsComplexSpace R) (k : IsComplexSpace T)
    [LocallyRingedSpace.IsOpenImmersion c.val] (y : T.space) :
    Depth.count R (c.val.base y) = Depth.count T y :=
  count_open c h k y

example (h : Boundary D) (z : (unionSpace D A).space) :
    Depth.count (unionSpace D A) z = (here D A ((embed D A).val.base z)).card :=
  formula h z

example (h : Boundary D) (A : Finset ι) :
    atLeast (unionSpace D A) 2 = singular (unionSpace D A) :=
  two_eq h A

example (h : Boundary D) (hn : 2 ≤ n) (ha : A.card ≤ n) :
    Smooth (unionSpace D A) (atLeast (unionSpace D A) n) :=
  top_smooth h hn ha

example [Finite ι] (h : Boundary D) (hn : 2 ≤ A.card)
    {q : S ⟶ unionSpace D A} (a : Stage q (atLeast (unionSpace D A) A.card)) (z : S.space) :
    Depth.count S z < A.card :=
  stage_drop h hn a z

example (Ω : Opens (H 4)) :
    ∃ (T : LocRingSpC) (q : T ⟶ unionSpace (plane Ω) Finset.univ),
      Stage q (atLeast (unionSpace (plane Ω) Finset.univ) 4) ∧
        ∀ z, Depth.count T z < 4 := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    stage_exists (A := Finset.univ) (coordinate_boundary Ω) (by simp)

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

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}


open Monomial.Separation Reduction LocalCoordinates
open scoped Classical
variable {A : Finset ι} {i j : ι}

open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {c : T ⟶ R} {d : ℕ}

open Monomial.LocalCrossing Monomial.Depth
open Filter
open scoped Topology
variable {E : σ → Set R.space}

open Dimension
open scoped ENat

example (g : Charts E) : Weil.ConstantDim R := g.constant

example (h : IsComplexSpace R) (g : Charts E) (x : R.space) :
    Depth.count R x ≤ ambient R x + 1 := g.local_bound h x

example (h : IsComplexSpace R) (hr : Reduced R) (g : NC R) (hd : dim R ≤ d) :
    Desingularizes R d := g.dimension h hr hd

example (g : NC R) (U : Opens R.space) : NC (R.restrict U) :=
  g.restrict (inclusion R U)

example [ConnectedSpace R.space] (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x, LocalPresentation R x) : FiniteResolution R :=
  ((nc_iff h hr).mpr g).connected h hr

example (h : IsComplexSpace R) (hr : Reduced R) (g : NC R) (hc : IsCompact K) :
    ∃ (V : Opens R.space) (n : ℕ), K ⊆ V ∧ Desingularizes (R.restrict V) n :=
  g.near_compact h hr hc

example (g : Normal R W) : NC (vanishing R W).object := hypersurface_nc g

example (g : Normal R W) (hd : dim R ≤ 4) :
    Desingularizes (vanishing R W).object 3 :=
  normal_2_72 g (by norm_num; exact hd)

example (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hn : Normal R (range c.val.base))
    (hd : dim R ≤ ((d+1 : ℕ) : Dimension.Value)) :
    Desingularizes T d := normal_embedded k hr hc hn hd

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

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}


open Monomial.Separation Reduction LocalCoordinates
open scoped Classical
variable {A : Finset ι} {i j : ι}

open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {c : T ⟶ R} {d : ℕ}

open Monomial.LocalCrossing Monomial.Depth
open Filter
open scoped Topology
variable {E : σ → Set R.space}

example (h : IsComplexSpace R) (hr : Reduced R) :
    NC R ↔ ∀ x, LocalPresentation R x := nc_iff h hr

example (h : IsComplexSpace R) (g : Charts E) (x : R.space) :
    ∀ᶠ y in 𝓝 x, Depth.count R y ≤ Depth.count R x := g.upper h x

example (h : IsComplexSpace R) (g : Charts E) (n : ℕ) :
    AnalyticSubset R (atLeast R n) := g.analytic h n

example (h : IsComplexSpace R) (g : Charts E) (b : Bounded R n) (hn : 2 ≤ n) :
    Smooth R (atLeast R n) ∧ atLeast R n ⊆ singular R :=
  ⟨g.smooth h b hn,g.subset h hn⟩

example (h : IsComplexSpace R) (g : Charts E) (hc : IsCompact (singular R)) :
    ∃ n, Bounded R (n+1) := g.bounded h hc

example (h : IsComplexSpace R) (hr : Reduced R) (g : NC R)
    (b : Bounded R 5) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π (atLeast R 5) ∧
      Over π (atLeast R 5) ∧ BlowsUp (vanishing R (atLeast R 5)) π :=
  Charts.stage g h hr b (by decide)

example (Ω : Opens (H m)) : NC (unionSpace (plane Ω) Finset.univ) :=
  nc_union (coordinate_boundary Ω) _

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

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}


open Monomial.Separation Reduction LocalCoordinates
open scoped Classical
variable {A : Finset ι} {i j : ι}

open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {c : T ⟶ R} {d : ℕ}

open Monomial.LocalCrossing Monomial.Depth
open Filter
open scoped Topology
variable {E : σ → Set R.space}

example (g : Charts E) (b : Bounded R 4)
    (u : Stage π (atLeast R 4)) :
    Charts (newMarks π (atLeast R 4) E) ∧ Bounded T 3 :=
  g.up b (by decide) u

example (k : IsComplexManifold R) (g : Charts E) : Boundary E :=
  g.boundary k

example (h : IsComplexSpace R) (hr : Reduced R) (g : NC R)
    (b : ∀ x, Depth.count R x ≤ 3) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
      Run π m ∧ m ≤ 2 ∧ Labelled T (π.val.base ⁻¹' singular R) :=
  g.resolve h hr b

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x, LocalPresentation R x) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
      (∃ n, Steps π (singular R) n) ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite :=
  LocalCrossing.remark_2_72 h hr g hc

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x, LocalPresentation R x) (b : ∀ x, Depth.count R x ≤ n+1) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) :=
  (bounded_2_72 h hr g b).input

example (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (h : Boundary D)
    (he : range c.val.base = selected D A) :
    Desingularizes T (A.card-1) := embedded_bound k hr hc h he

example (Ω : Opens (H 8)) :
    Desingularizes (unionSpace (plane Ω) Finset.univ) 7 := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    union_bound (coordinate_boundary Ω) Finset.univ

end
end Example3
