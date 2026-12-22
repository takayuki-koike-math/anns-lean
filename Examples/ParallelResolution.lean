import ANNS.ChapterIII.ParallelResolution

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

open Monomial.LocalCrossing Monomial.Depth
open Filter
open scoped Topology
variable {E : σ → Set R.space}

open Dimension
open scoped ENat

example (h : IsComplexSpace R) (hr : Reduced R) :
    NC R ↔ ∀ x ∈ singular R, LocalPresentation R x := singular_iff h hr

example (g : IsComplexManifold R) : NC R := nc_manifold g

example (h : IsComplexSpace R) (hr : Reduced R) :
    NC (R.restrict (goodPart R)) := on_good h hr

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ K ∩ singular R, LocalPresentation R x)
    (hc : IsCompact (K ∩ singular R)) :
    ∃ (V : Opens R.space) (n : ℕ), K ⊆ V ∧ Desingularizes (R.restrict V) n :=
  resolve_near_compact h hr g hc

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x)
    (b : ∀ x ∈ singular R, Depth.count R x ≤ 2) : Desingularizes R 1 :=
  singular_bound h hr g b

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x)
    (b : ∀ x ∈ singular R, localDim R x ≤ n) : Desingularizes R n :=
  singular_dimension h hr g b

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x)
    (hc : IsCompact (singular R)) : FiniteResolution R :=
  singular_compact h hr g hc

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

open Resolution.Parallel
variable (P : Family ι R) (Q : Family ι S) (H : Family ι T)
variable (f : ∀ i, P.obj i ⟶ Q.obj i)

open Crossings
variable {A' : Set P.total.space} {B' : Set Q.total.space}

example (D : ∀ i, Set (Q.obj i).space) :
    (P.map Q f).val.base ⁻¹' Q.assemble D =
      P.assemble (fun i => (f i).val.base ⁻¹' D i) := P.pull_assemble Q f D

example (h : IsComplexSpace P.total)
    (a : ∀ i, Smooth (P.obj i) ((P.enter i).val.base ⁻¹' A')) : Smooth P.total A' :=
  P.smooth h a

example [Countable ι] :
    Simple P.total A' ↔ ∀ i, Simple (P.obj i) ((P.enter i).val.base ⁻¹' A') :=
  P.simple_iff

example (k : IsComplexSpace Q.total)
    (a : ∀ i, IsProperMap (f i).val.base) : IsProperMap (P.map Q f).val.base :=
  P.proper Q f k a

example (a : ∀ i, Away (f i) ((Q.enter i).val.base ⁻¹' B')) :
    Away (P.map Q f) B' := P.away Q f a

example [Countable ι] (a : ∀ i, Over (f i) ((Q.enter i).val.base ⁻¹' B')) :
    Over (P.map Q f) B' := P.over Q f a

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

open Resolution.Parallel
variable (P : Family ι R) (Q : Family ι S) (H : Family ι T)
variable (f : ∀ i, P.obj i ⟶ Q.obj i)

example (p : ∀ i, P.obj i ⟶ S) : ∃! u : P.total ⟶ S, ∀ i, P.enter i ≫ u = p i :=
  P.desc p

example (g : ∀ i, Q.obj i ⟶ H.obj i) :
    P.map Q f ≫ Q.map H g = P.map H (fun i => f i ≫ g i) := P.map_comp Q H f g

example (a : ι) : Nonempty (Square (Q.enter a) (f a) (P.map Q f)) := P.square Q f a

example [Countable ι] (h : ∀ i, IsComplexSpace (P.obj i)) :
    IsComplexSpace P.total := P.complex h

example [Countable ι] (h : ∀ i, IsComplexManifold (P.obj i)) :
    IsComplexManifold P.total := P.manifold h

example (h : ∀ i, Reduced (P.obj i)) : Reduced P.total := P.reduced h

example (C : Set P.total.space) :
    IsCompact C ↔ (P.index '' C).Finite ∧ ∀ a, IsCompact ((P.enter a).val.base ⁻¹' C) :=
  P.compact_iff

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

open Resolution.Parallel
variable (P : Family ι R) (Q : Family ι S) (H : Family ι T)
variable (f : ∀ i, P.obj i ⟶ Q.obj i)

open Monomial.LocalCrossing Crossings

example (a : P.Partition) : ∃ e : P.total ≅ R, e.hom = P.projection :=
  P.projection_iso a

example (a : Q.Partition) (l : ι) :
    Nonempty (Square (Q.proj l) (f l) (P.toBase Q f)) := P.square_on Q f a l

example [Countable ι] (a : P.Partition) (h : IsComplexSpace R) (hr : Reduced R) :
    Resolved R ↔ ∀ l, Resolved (P.obj l) := P.resolve_iff a h hr

example (h : IsComplexSpace R) (hr : Reduced R) (hd : Weil.ConstantDim R) :
    Resolved R ↔ ∀ l, Resolved (R.restrict (dimensionPart hd l)) :=
  Resolution.Parallel.dimension_iff h hr hd

example (a : Normal R W) : Resolved (vanishing R W).object :=
  Resolution.Parallel.hypersurface a

example (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hn : Normal R (range c.val.base)) :
    Resolved T := Resolution.Parallel.embedded h hr hc hn

example (h : IsComplexSpace R) (hr : Reduced R) (g : NC R) (l : ℕ) :
    Desingularizes (R.restrict (dimensionPart (Charts.constant g) l)) l :=
  finite_part h hr g l

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
      ∃ t : Tower π (singular R), ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {l : ℕ | ¬ IsoOver (t.edge l) (preOpen (t.initial l) U)}.Finite :=
  Resolution.Parallel.remark_2_72 h hr g

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalModel R x) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) :=
  (unlabelled_2_72 h hr g).input

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ K ∩ singular R, LocalModel R x) :
    K ⊆ (goodPart R : Set R.space) ∧ Resolved (R.restrict (goodPart R)) :=
  near_set h hr g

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

open Resolution.Parallel
variable (P : Family ι R) (Q : Family ι S) (H : Family ι T)
variable (f : ∀ i, P.obj i ⟶ Q.obj i)

open Crossings Filter
variable {A' : Set P.total.space} {B' : Set Q.total.space}

variable [Countable ι] (t : ∀ i, Tower (f i) ((Q.enter i).val.base ⁻¹' B'))

example (a : Over π ∅) : Stage π ∅ := empty_stage a

example (D : ∀ i, Set (Q.obj i).space)
    (b : ∀ i, Stage (f i) (D i)) : Stage (P.map Q f) (Q.assemble D) :=
  P.stage_assemble Q f b

example (u : Tower π W) (a : AnalyticSubset R W) (h : Dense Wᶜ) (l : ℕ) :
    Over (u.tail l) ((u.initial l).val.base ⁻¹' W) := tail_over u a h l

include t in
example (a : AnalyticSubset Q.total B') (h : Dense B'ᶜ)
    {C : Set Q.total.space} (hc : IsCompact C) :
    ∀ᶠ l in Filter.atTop, ∀ i, ∃ E ⊆ ((t i).initial l).val.base ⁻¹'
        ((Q.enter i).val.base ⁻¹' (B' \ C)),
      Over ((t i).tail l) E ∧ Over ((t i).edge l) E := P.uniform Q t a h hc

include t in
example (a : AnalyticSubset Q.total B') (h : Dense B'ᶜ) :
    Nonempty (Tower (P.map Q f) B') := ⟨P.tower Q t a h⟩

include t in
example (a : AnalyticSubset Q.total B') (h : Dense B'ᶜ) :
    Over (P.map Q f) B' := (P.tower Q t a h).modification a h

include t in
example (a : AnalyticSubset Q.total B') (h : Dense B'ᶜ)
    (U : Opens Q.total.space) (hu : IsCompact (closure (U : Set Q.total.space))) :
    {n : ℕ | ¬ IsoOver ((P.tower Q t a h).edge n)
      (preOpen ((P.tower Q t a h).initial n) U)}.Finite :=
  (P.tower Q t a h).locally_finite hu

end
end Example4
