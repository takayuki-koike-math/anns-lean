import ANNS.ChapterIII.MarkedContactTheorem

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

include h a b in
example (e : AlongCenter I Z (n+d)) (y : T.space) :
    (control π Z (derivativeIdeal I d) n).atPoint y ≤
      (derivativeIdeal (control π Z I (n+d)) d).atPoint y := e.giraud h a b y

include h a b in
example (e : AlongCenter I Z n) (hd : d ≤ n) :
    locus (control π Z I n) (d+1) ⊆ π.val.base ⁻¹' locus I (d+1) := e.order_drop h a b hd

include h a b in
example (e : AlongCenter I Z n) :
    locus (control π Z I n) n ⊆ π.val.base ⁻¹' locus I n := e.locus_up h a b

include h a b in
example (e : AlongCenter I Z n) (w : MaximalOrder I n) :
    MaximalOrder (control π Z I n) n := w.transform h a b e

include h b in
example (hy : π.val.base y ∈ Z) :
    HasOrder ((exceptional π Z).atPoint y) 1 := exceptional_order h b hy

include h b in
example (e : AlongCenter A.ideal Z n) (hy : π.val.base y ∈ Z) (k : ℕ) :
    y ∈ locus (A.up b e).ideal k ↔ y ∈ locus (A.pull π).ideal (n+k) :=
  transformed_order h b e hy k

include h b in
example (e : AlongCenter A.ideal Z n) (hy : π.val.base y ∈ Z) :
    y ∈ locus (A.up b e).ideal n ↔ y ∈ locus (A.pull π).ideal (2*n) := twice h b e hy

include h b in
example (e : AlongCenter A.ideal Z n) (hy : π.val.base y ∈ Z) (w : MaximalOrder A.ideal n) :
    y ∉ locus (A.pull π).ideal (2*n+1) := twice_bound h b e w hy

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

open AnalyticGeometry.Codimension IdentityGluing

include h in
example (hn : 0 < n) (w : HasOrder (A.atPoint x) n) :
    ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
      ∃ (y : T.space) (W : Set T.space), i.val.base y = x ∧ y ∈ W ∧
        MaximalOrder (A.pull i).ideal n ∧ MaximalContact (A.pull i) n W :=
  maximal_contact h hn w

include h in
example (w : HasOrder (A.atPoint x) (1+n)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (B : Marked.FiniteIdeal T) (y : T.space), i.val.base y = x ∧
        Contact (OpenRestriction.manifold i h) (A.pull i) n B ∧ y ∈ B.ideal.support :=
  local_contact h w

include h in
example : SimpleEquation A ↔
    Smooth R A.ideal.support ∧ PureCodim R A.ideal.support 1 ∧
      vanishing R A.ideal.support = A.ideal := simple_iff h

include h b in
example (hy : π.val.base y ∈ Z) (e : (A.pull π).atPoint y ≤ (exceptional π Z).atPoint y ^ (d+1)) :
    π.val.base y ∈ locus A.ideal (d+1) := reflects_power h b hy e

include h b in
example (v : MaximalOrder A.ideal n) (e : AlongCenter A.ideal Z n) (hy : π.val.base y ∈ Z) :
    ¬ (A.up b e).atPoint y ≤ (exceptional π Z).atPoint y := no_exceptional h b v e hy

include h b in
example (w : SimpleEquation A) (e : AlongCenter A.ideal Z 1) :
    strict π Z A.ideal.support = (A.up b e).ideal.support := strict_equation h b w e

include h in
example (c : Contact h A n B) : MaximalContact A (1+n) B.ideal.support := c.geometric

include h in
example (c : Contact h A n B) (f : r.Follow A (1+n) D) :
    Smooth T (r.strictImage B.ideal.support) ∧ PureCodim T (r.strictImage B.ideal.support) 1 ∧
      locus D.ideal (1+n) ⊆ r.strictImage B.ideal.support ∧
      ∃ E, r.Follow B 1 E ∧ Contact (r.manifold h) D n E ∧
        E.ideal = vanishing T (r.strictImage B.ideal.support) := f.hypersurface c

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

include h b in
example (e : AlongCenter A.ideal Z n) (i : Modules.Invertible A.ideal.asModule) :
    Modules.Invertible (A.up b e).ideal.asModule := e.invertible h b i

include h b in
example (e : AlongCenter A.ideal Z (1+n)) (w : Contact h A n B) :
    Contact (RegularCenter.manifold h b) (A.up b e) n (B.up b (w.along e)) := w.up b e

example (f : r.Follow A n D) (g : r.Follow A n E) : D = E := f.unique g

include h in
example (f : r.Follow A n D) (w : r.Unrestricted) :
    Steps π (locus A.ideal n) k := f.steps h w

include h in
example (f : r.Follow A n D) (w : r.Unrestricted) (hn : 0 < n)
    (ha : Dense A.ideal.supportᶜ) : Over π (locus A.ideal n) :=
  f.modification h w hn ha

include h in
example (f : r.Follow A n D) (w : MaximalOrder A.ideal n) : MaximalOrder D.ideal n :=
  f.maximum h w

include h in
example (f : r.Follow A (n+d) D) :
    ∃ E, r.Follow (A.derived h d) n E ∧ E ≤ D.derived (r.manifold h) d := f.giraud h

include h in
example (f : r.Follow A (1+n) D) (w : Contact h A n B) :
    ∃ E, r.Follow B 1 E ∧ Contact (r.manifold h) D n E := f.contact w

include h in
example (f : r.Follow A (1+n) D) (w : Contact h A n B) :
    ∃ E, r.Follow B 1 E ∧ SimpleEquation E ∧ locus D.ideal (1+n) ⊆ E.ideal.support :=
  f.persists w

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

include h a in
example (hk : IsCompact K) (he : K.Nonempty) (e : NonzeroOnComponents I) :
    ∃ (n : ℕ) (U : Opens R.space), K ⊆ U ∧
      MaximalOrder (extendIdeal (inclusion R U) I) n ∧ ∃ x ∈ K, x ∈ locus I n :=
  maximum_of_dense h a hk he (e.dense h a)

include h in
example (u : 0 < n) (v : 0 < m) :
    locus (A.mix n B m).ideal (n*m) = locus A.ideal n ∩ locus B.ideal m :=
  FiniteIdeal.locus_mix h u v

include h in
example (u : 0 < n) (v : 0 < m) (z : Smooth R Z) :
    AlongCenter (A.mix n B m).ideal Z (n*m) ↔
      AlongCenter A.ideal Z n ∧ AlongCenter B.ideal Z m := along_mix h z u v

example (b : Stage π Z) (e : AlongCenter A.ideal Z n) (g : AlongCenter B.ideal Z m) :
    (A.mix n B m).up b (e.mix g) = (A.up b e).mix n (B.up b g) m :=
  FiniteIdeal.up_mix b e g

example (b : Stage π Z) (e : AlongCenter A.ideal Z n) (g : AlongCenter B.ideal Z m)
    (t : IsComplexManifold T) (u : 0 < n) (v : 0 < m) :
    locus ((A.mix n B m).up b (e.mix g)).ideal (n*m) =
      locus (A.up b e).ideal n ∩ locus (B.up b g).ideal m :=
  FiniteIdeal.locus_up_mix t b e g u v

include h in
example (t : HasOrder (A.atPoint x) m) (e : HasOrder (B.atPoint x) n) :
    HasOrder ((A*B).atPoint x) (m+n) := by
  rw [FiniteIdeal.mul_at]
  exact order_mul h t e

example (b : Stage π Z) (e : AlongCenter A.ideal Z n) (t : IsComplexManifold T)
    (v : HasOrder ((A.up b e).atPoint y) m) (u : HasOrder ((exceptional π Z).atPoint y) 1) :
    HasOrder ((A.pull π).atPoint y) (n+m) := order_total t b e v u

end
end Example3
