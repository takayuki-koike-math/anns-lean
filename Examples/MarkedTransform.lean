import ANNS.ChapterIII.MarkedTransform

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

open IdentityGluing
variable (b : Stage π Z) (e : AlongCenter I Z n) (a : LocallyFinitelyGenerated I.asModule)
variable {A B : Marked.FiniteIdeal R}

include b e a in
example : (control π Z I n).IsCoherent := e.coherent a b

include b e a in
example (h : IsComplexManifold R) (q : T.space) :
    Ideal.map (Pullback.sharp π q) (I.atPoint (π.val.base q)) =
      (vanishing T (π.val.base ⁻¹' Z)).atPoint q ^ n * (control π Z I n).atPoint q :=
  e.stalk a b h q

include b e a in
example (hn : 0 < n) :
    π.val.base ⁻¹' I.support = (π.val.base ⁻¹' Z) ∪ (control π Z I n).support :=
  e.zero_set a b hn

include b e a in
example (i : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (q : S ⟶ L) (D : Square i q π) :
    extendIdeal D.lift (control π Z I n) =
      control q (i.val.base ⁻¹' Z) (extendIdeal i I) n := e.square a b D

include b e a in
example (h : IsComplexManifold R) (t : RegularCenter.Test I Z (π.val.base y) n) :
    y ∉ (control π Z I n).support := e.unit_test a b h t

example (p : AlongCenter A.ideal Z n) (q : AlongCenter B.ideal Z m) :
    (A * B).up b (p.mul q) = A.up b p * B.up b q := Marked.FiniteIdeal.up_mul b p q

example (p : AlongCenter A.ideal Z n) (q : AlongCenter B.ideal Z n) :
    (A ⊔ B).up b (p.sup q) = A.up b p ⊔ B.up b q := Marked.FiniteIdeal.up_sup b p q

example (p : AlongCenter A.ideal Z n) (d : ℕ) :
    (A ^ d).up b (p.pow d) = A.up b p ^ d := Marked.FiniteIdeal.up_pow b p d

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

example {P : Marked.System R} (h : Marked.Local P) (k : IsComplexSpace R) :
    (conditions P).IsCoherent := h.coherent k

example (h : LocallyFinitelyGenerated I.asModule) (g : LocallyFinitelyGenerated J.asModule) :
    Marked.Local (R := R) (fun p => (I.atPoint p ⊔ J.atPoint p)^d * I.atPoint p) :=
  (((Marked.local_iff.mpr h).sum (Marked.local_iff.mpr g)).pow d).mul (Marked.local_iff.mpr h)

example (a : LocallyFinitelyGenerated I.asModule) (b : Modules.Invertible J.asModule)
    (e : Marked.Divisible I J n) : ∃! F, Factors I J n F := e.existsUnique a b

example (a : LocallyFinitelyGenerated I.asModule) (b : Modules.Invertible J.asModule)
    (e : Marked.Divisible I J n) : LocallyFinitelyGenerated (Marked.remove I J n).asModule :=
  e.finite a b

example (a : LocallyFinitelyGenerated I.asModule) (b : Modules.Invertible J.asModule)
    (e : Marked.Divisible I J n) (p : R.space) :
    I.atPoint p = J.atPoint p ^ n * (Marked.remove I J n).atPoint p := e.factors a b p

example (a : LocallyFinitelyGenerated I.asModule) (b : Modules.Invertible J.asModule)
    (e : Marked.Divisible I J n) (k : Modules.Invertible (extendIdeal π J).asModule) :
    extendIdeal π (Marked.remove I J n) =
      Marked.remove (extendIdeal π I) (extendIdeal π J) n := e.remove_pull a b π k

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

include h in
example (hz : Smooth R Z) (hx : x ∈ Z) :
    ∃ r, Nonempty (Frame (constants R x) ((vanishing R Z).atPoint x) (Fin r)) :=
  normal_frame h hz hx

include h in
example (hz : Smooth R Z) (hx : x ∈ Z) {D : Ideal (LocalRing R x)} :
    jet (constants R x) D k ≤ (vanishing R Z).atPoint x ↔
      D ≤ (vanishing R Z).atPoint x ^ (k+1) := normal_test h hz hx

include h a

example : (derivativeIdeal I k).IsCoherent := derivative_coherent h a k

example : AnalyticSubset R (locus I n) := analytic_locus h a n

example (hz : Smooth R Z) : AlongCenter I Z n ↔ Z ⊆ locus I n := centre_iff h a hz

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    derivativeIdeal (extendIdeal i I) n = extendIdeal i (derivativeIdeal I n) :=
  derivative_open h a i n

example : locus (derivativeIdeal I k) (n+1) = locus I (n+1+k) :=
  derivative_locus h a n k

example (hz : Smooth R Z) :
    AlongCenter (derivativeIdeal I k) Z (n+1) ↔ AlongCenter I Z (n+1+k) :=
  derivative_along h a hz

example (hx : x ∈ locus I (n+1)) (hn : x ∉ locus I (n+1+1)) :
    ∃ z ∈ (derivativeIdeal I n).atPoint x, z ∈ maximalIdeal (LocalRing R x) ∧
      z ∉ maximalIdeal (LocalRing R x) ^ 2 := linear_member h a hx hn

end
end Example2

section Example3
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Marked SurfaceDescent.Curve
set_option autoImplicit false
noncomputable section
open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable [Fintype ι]

variable {σ : Type}

example (g : D ≤ P ^ (n+k)) : jet α D k ≤ P ^ n := jet_estimate _ g

example (w : Frame α P ι) : jet α D k ≤ P ↔ D ≤ P ^ (k+1) := w.criterion

example (w : Frame α P ι) (h : D ≤ P ^ (k+1)) (hn : ¬ D ≤ P ^ (k+1+1)) :
    jet α D k ≤ P ∧ ¬ jet α D k ≤ P ^ 2 := w.sharp h hn

example (e : A ≃+* B) (h : ∀ c, e (α c) = β c) :
    jet β (Ideal.map e.toRingHom D) n = Ideal.map e.toRingHom (jet α D n) :=
  jet_map e h D n

example [IsLocalRing A] [IsNoetherianRing A] (w : Frame α (maximalIdeal A) ι)
    (h : Coeff α) (g : FieldDer α) :
    g x = ∑ i, g (w.coord i) * w.dir i x := w.expansion h g x

example [IsLocalRing A] [IsNoetherianRing A] (w : Frame α (maximalIdeal A) ι)
    (h : Coeff α) (s : σ → A) (e : D = Ideal.span (range s)) :
    Marked.diff α D = D ⊔ Ideal.span (range fun p : ι × σ => w.dir p.1 (s p.2)) :=
  w.diff_generators h e

example : Marked.diff α (D ^ (n+1)) ≤ D ^ n * Marked.diff α D := diff_pow _ _ _

end
end Example3
