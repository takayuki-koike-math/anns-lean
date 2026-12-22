import ANNS.ChapterIII.MonomialSeparation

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

variable {a : Form R Z x m (n+1)} {b : Aligned D C x m (n+1)}

open Filter
open scoped Topology Classical
variable [Fintype ι] {w : σ → ι → ℕ}

attribute [local instance] OpenLift.incl_open

open LocalCoordinates

example (h : Boundary D) (w : σ → ι → ℕ) :
    (ideal D w).IsCoherent ∧ ideal D w = ideal D (basisWeight w) :=
  ⟨h.ideal_coherent w,h.finite_system w⟩

example [Nonempty σ] (h : Boundary D) (w : σ → ι → ℕ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (ideal D w) π := h.resolution w

example (Ω : Opens (H m)) (w : ℕ → Fin m → ℕ) :
    ∃ (I : DefiningIdeal (model Ω)), I.IsCoherent ∧
      (∀ p : Ω, I.atPoint p = Ideal.span (Set.range fun t =>
        globalGerm (model Ω) p (Monomial.function Ω (w t)))) ∧
      ∃ (T : LocRingSpC) (π : T ⟶ model Ω), LogResolution I π :=
  coordinates_2_71 Ω w

example (h : Boundary D) (d : Stage π (stratum D C)) (hc : C.Nonempty) :
    extendIdeal π (ideal D w) = ideal (upstairs π D C) (update C w) :=
  h.system_pull w hc d

example (Ω : Opens (H 3)) (d : Fin 3 → ℕ) :
    ∃ (T : LocRingSpC) (π : T ⟶ model Ω),
      LogResolution (ideal (plane Ω) (fun t i => if i = t then d i else 0)) π :=
  (coordinate_boundary Ω).resolution _

example (Ω : Opens (H 5)) :
    ∃ (I : DefiningIdeal (model Ω)), I.IsCoherent ∧
      (∀ p : Ω, I.atPoint p =
        ⨆ i : (↑({0,2,4} : Finset (Fin 5))), Ideal.span {variableGerm p i.val ^ 3}) ∧
      ∃ (T : LocRingSpC) (π : T ⟶ model Ω),
        Stage π (stratum (plane Ω) {0,2,4}) ∧ LogResolution I π ∧
        ∀ z, (extendIdeal π I).atPoint z =
          (vanishing T (π.val.base ⁻¹' stratum (plane Ω) {0,2,4})).atPoint z ^ 3 :=
  coordinate_powers Ω ⟨0,by simp⟩ (by decide)

example (f : model Ω ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val]
    (hi : I.IsCoherent) (p : Ω) (w : ℕ → Fin m → ℕ)
    (he : Ideal.map (Pullback.sharp f p) (I.atPoint (f.val.base p)) =
      Ideal.span (Set.range fun t => globalGerm (model Ω) p (Monomial.function Ω (w t)))) :
    ∃ U : Opens R.space, f.val.base p ∈ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      LogResolution (Resolution.restrict I U) π := by
  obtain ⟨U,hu,T,π,d,_⟩ := chart_2_71 (K := {f.val.base p}) f hi.1 w
    (fun _ hx => ⟨p,(mem_singleton_iff.mp hx).symm,he⟩)
  exact ⟨U,hu rfl,T,π,d⟩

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

example (h : Boundary D) :
    singular (unionSpace D A) = (embed D A).val.base ⁻¹' seam D A :=
  Separation.singular_eq h A

example (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    Smooth (unionSpace D A) (Separation.center D A C) ∧
      Separation.center D A C ⊆ singular (unionSpace D A) :=
  ⟨center_smooth h hc hn,center_singular h hc hn⟩

example (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card)
    (d : Stage π (stratum D C)) :
    ∃ q : unionSpace (upstairs π D C) (carried A) ⟶ unionSpace D A,
      Stage q (Separation.center D A C) ∧
      q.val.base ⁻¹' marked D A = marked (upstairs π D C) (carried A) := by
  obtain ⟨q,e,s⟩ := restrict_step h hc hn d
  exact ⟨q,s,marked_eq h hc hn e⟩

example [Fintype ι] (h : Boundary D) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ),
      n ≤ A.card.choose 2 ∧ Run f n ∧ IsComplexManifold T ∧
      Steps f (singular (unionSpace D A)) n ∧ Over f (singular (unionSpace D A)) :=
  finite_bound h A

example (Ω : Opens (H 3)) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace (plane Ω) Finset.univ) (n : ℕ),
      n ≤ 3 ∧ Run f n ∧ IsComplexManifold T := by
  obtain ⟨T,f,n,hn,r,hm,_⟩ := coordinate_bound Ω
  exact ⟨T,f,n,hn.trans (by decide),r,hm⟩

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

example {c : T ⟶ R} (h : Boundary D) (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (he : range c.val.base = stratum D C)
    (s : σ ↪ ι) (hs : ∀ j, s j ∉ C) : Boundary (traceLabels c D s) :=
  trace_stratum h k hr hc he hs

example (h : Boundary D) (he : seam D A = ∅) :
    Boundary (residual D A) := residual_boundary h he

example [Fintype ι] (h : Boundary D) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ), Run f n ∧
      2*n ≤ (pending (faces D) A).ncard ∧ Labelled T (f.val.base ⁻¹' marked D A) :=
  marked_resolution h A

example (h : Boundary D) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ), n ≤ A.card.choose 2 ∧
      IsComplexManifold T ∧ Over f (singular (unionSpace D A)) ∧
      Steps f (singular (unionSpace D A)) n ∧ Simple T (f.val.base ⁻¹' singular (unionSpace D A)) :=
  resolve_simple h A

example (Ω : Opens (H 4)) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace (plane Ω) Finset.univ) (n : ℕ),
      n ≤ 6 ∧ IsComplexManifold T ∧
      Simple T (f.val.base ⁻¹' singular (unionSpace (plane Ω) Finset.univ)) := by
  obtain ⟨T,f,n,r,hl,hb⟩ := resolve_all (coordinate_boundary Ω)
  rw [Fintype.card_fin] at hl
  exact ⟨T,f,n,hl.trans (by decide),r.smooth,hb.simple⟩

end
end Example2
