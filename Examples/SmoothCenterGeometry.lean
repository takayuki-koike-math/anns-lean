import ANNS.ChapterIII.SmoothCenterGeometry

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

example (h : IsComplexManifold R) (hz : Smooth R Z) (hd : Dense Zᶜ) (hx : x ∈ Z) :
    ∃ m n, Nonempty (Form R Z x m (n+1)) := Adapted.form h hz hd hx

example (h : IsComplexManifold R) (hz : Smooth R Z) (hm : SmoothLocus.At R Z x m) :
    Nonempty (Form R Z x m (Codimension.atPoint R Z x)) := Adapted.codimension h hz hm

example (h : IsComplexManifold R) (hz : Smooth R Z) (hd : PureCodim R Z n)
    (hw : W ∈ Components.components R Z) : Smooth R W := Adapted.component h hz hd hw

example (h : IsComplexManifold R) (hz : Smooth R Z)
    (hd : PureCodim R Z 1) : Simple R Z := Adapted.smooth_simple h hz hd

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

example (h : IsComplexManifold R) (a : Stage π Z) :
    extendIdeal π (vanishing R Z) = vanishing T (π.val.base ⁻¹' Z) :=
  RegularCenter.total_ideal h a

example {A : Type} [CommRing A] (ν : A →+* ℂ) (P D : Ideal A) (s : Fin k → A)
    (hd : D ≤ P ^ m) (hs : P = Ideal.span (range s)) (hp : ∀ i, s i ^ m ∈ D) :
    RegularCenter.Initial ν D P m :=
  RegularCenter.Initial.powers ν hd hs (fun i => (le_sup_left : D ≤ D ⊔ RingHom.ker ν * P ^ m) (hp i))

example (h : IsComplexManifold R) (a : Stage π Z)
    (t : RegularCenter.Test I Z (π.val.base y) m) :
    (extendIdeal π I).atPoint y = (vanishing T (π.val.base ⁻¹' Z)).atPoint y ^ m :=
  RegularCenter.transform h a t

example (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (hs : Smooth R I.support) (hr : Reduced I.object) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π I.support ∧ LogResolution I π :=
  RegularCenter.reduced h hi hd hs hr

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hs : ∀ x ∈ K ∩ I.support, ∃ n, SmoothLocus.At R I.support x n)
    (ht : ∀ x ∈ K ∩ I.support, ∃ m, RegularCenter.Test I I.support x m) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        Stage π (Resolution.restrict I U).support ∧
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil a.smooth D) :=
  RegularCenter.smooth_2_71 h hi hn hs ht

example (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ)
    (hs : ∀ x ∈ K ∩ I.support, ∃ n, SmoothLocus.At R I.support x n)
    (hr : ∀ x ∈ K ∩ I.support, (I.atPoint x).IsRadical) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      Stage π (Resolution.restrict I U).support ∧ LogResolution (Resolution.restrict I U) π :=
  RegularCenter.radical_neighborhood h hi hd hs hr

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

example (a : Stage π Z) : BlowsUp (vanishing R Z) π := RegularCenter.universal a

example (h : IsComplexManifold R) (a : Stage π Z) :
    IsComplexManifold T ∧ Smooth T (π.val.base ⁻¹' Z) ∧ Simple T (π.val.base ⁻¹' Z) :=
  ⟨RegularCenter.manifold h a,RegularCenter.smooth h a,RegularCenter.simple h a⟩

example (h : IsComplexManifold R) (hz : Smooth R Z) (hd : Dense Zᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π Z ∧ BlowsUp (vanishing R Z) π ∧ IsComplexManifold T ∧
      Smooth T (π.val.base ⁻¹' Z) ∧ Simple T (π.val.base ⁻¹' Z) :=
  RegularCenter.step h hz hd

example (a : Steps π Z k) (hy : ModeledAt R (π.val.base y) n) : ModeledAt T y n :=
  RegularCenter.steps_at a hy

example (h : PureDim R n) (a : Steps π Z k) : PureDim T n :=
  RegularCenter.steps_pure h a

example (h : IsComplexManifold R) (t : Tower π Z) : IsComplexManifold T :=
  RegularCenter.tower_manifold h t

example (t : Tower π Z) (hy : ModeledAt R (π.val.base y) n) : ModeledAt T y n :=
  RegularCenter.tower_at t hy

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

open AnalyticGeometry.Codimension
variable {m r : ℕ} {A : Set T.space}

variable (P : Data R T)

example (Q : Data R J.object) (hj : LocallyFinitelyGenerated J.asModule) :
    ∃ e : (extendIdeal P.right J).object ≅ Q.obj,
      e.hom ≫ P.subset Q = (extendIdeal P.right J).inclusionMap :=
  P.fiber_iso Q hj

example (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexSpace T)
    (ha : AnalyticSubset T A) :
    extendIdeal P.right (vanishing T A) = vanishing P.obj (P.right.val.base ⁻¹' A) :=
  P.fiber_ideal h hr k ha

example {z : P.obj.space} (hl : ModeledAt R (P.left.val.base z) m)
    (hr : ModeledAt T (P.right.val.base z) r) : ModeledAt P.obj z (m+r) :=
  P.dimension hl hr

example (h : IsComplexManifold R) (k : IsComplexManifold T) : IsComplexManifold P.obj :=
  P.manifold h k

example (h : IsComplexManifold R) (k : IsComplexSpace T) (ha : Smooth T A) :
    Smooth P.obj (P.right.val.base ⁻¹' A) := P.preimage h k ha

example (h : IsComplexManifold R) (k : IsComplexManifold T) (ha : Smooth T A)
    (hd : PureCodim T A r) : PureCodim P.obj (P.right.val.base ⁻¹' A) r :=
  P.pure_codim h k ha hd

end
end Example3
