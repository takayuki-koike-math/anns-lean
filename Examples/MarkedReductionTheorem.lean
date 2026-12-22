import ANNS.ChapterIII.MarkedReductionTheorem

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

include h in
example (hd : 0 < d) : Marked.Equivalent (A ^ d) (n*d) A n :=
  Marked.Equivalent.power A n h hd

include h in
example (hn : 0 < n) (hm : 0 < m) :
    r.Ends (A.mix n B m) (n*m) Y ↔ ∃ U V, r.Ends A n U ∧ r.Ends B m V ∧ Y = U ∩ V :=
  Marked.Route.ends_mix h hn hm

example (f : r.Follow A n D) (g : r.Follow B m E) :
    r.Follow (A*B) (n+m) (D*E) := f.mul g

example (f : r.Follow A n D) (g : r.Follow B m E) :
    r.Follow (A.mix n B m) (n*m) (D.mix n E m) := f.mix g

include h in
example (hn : 0 < n) (hm : 0 < m) (f : r.Follow (A.mix n B m) (n*m) E) :
    ∃ U V, r.Follow A n U ∧ r.Follow B m V ∧ E = U.mix n V m := f.split_mix h hn hm

include h in
example (hn : 0 < n) (e : B ≤ A.derived h d) : Dominates A (n+d) B n :=
  Dominates.derivative h hn e

include h in
example : Marked.Equivalent (A.coefficient h n) (factorial (n+1)) A (n+1) :=
  A.coefficient_equiv h n

include h in
example (z : Smooth R Z) :
    AlongCenter (A.coefficient h n).ideal Z (factorial (n+1)) ↔
    AlongCenter A.ideal Z (n+1) :=
  Marked.Equivalent.centres (A.coefficient_equiv h n) h z

include h in
example (f : r.Follow A (n+1) D) :
    ∃ E, r.Follow (A.coefficient h n) (factorial (n+1)) E ∧
      locus E.ideal (factorial (n+1)) = locus D.ideal (n+1) ∧
      Marked.Equivalent D (n+1) E (factorial (n+1)) :=
  Marked.FiniteIdeal.coefficient_follow h f

include h in
example (hd : ModeledAt R x (d+1)) (ho : SurfaceDescent.HasOrder (A.atPoint x) (n+1)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (H : LocRingSpC) (j : H ⟶ T) (y : H.space) (P : Marked.FiniteIdeal H),
      i.val.base (j.val.base y) = x ∧ IsComplexManifold H ∧ ModeledAt H y d ∧
      ∀ (K : Set T.space) (k : ℕ), Clears P (factorial (n+1)) (j.val.base ⁻¹' K) k →
        Clears (A.pull i) (n+1) K k := by
  obtain ⟨T,i,hi,N,y,hy,_,hm,he,_,_,hl⟩ := Marked.local_reduction h hd ho
  exact ⟨T,i,hi,N.ideal.object,N.ideal.inclusionMap,y,_,hy,hm,he,hl⟩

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
variable (w : Contact h A n M) (p : r.Follow M 1 N) (f : r.Follow A (n+1) D)
    (v : r.Follow (A.coefficient h n) (factorial (n+1)) E)

include h in
example (a : SimpleEquation M) : IsComplexManifold M.ideal.object := a.manifold h

include h in
example (a : SimpleEquation M) (z : M.ideal.base) (hd : ModeledAt R z.val (d+1)) :
    ModeledAt M.ideal.object z d := a.dim h z hd

include h p f in
example (a : SimpleEquation M) : ∃ G, r.Follow (A.derived h 1) n G ∧
    G ≤ D.derived (r.manifold h) 1 ∧ TransverseAlong N D G := p.successive h f a

include h p f v in
example (a : SimpleEquation M) (z : N.ideal.base) :
    z ∈ locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) ↔
      z.val ∈ locus D.ideal (n+1) := p.coefficient_test h a f v z

include w p f v in
example :
    N.ideal.inclusionMap.val.base '' locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) =
      locus D.ideal (n+1) := Marked.Route.Follow.coefficient_image w p f v

include w p f v in
example {U : Set N.ideal.object.space} (hu : Smooth N.ideal.object U) :
    AlongCenter (E.pull N.ideal.inclusionMap).ideal U (factorial (n+1)) ↔
      AlongCenter D.ideal (N.ideal.inclusionMap.val.base '' U) (n+1) :=
  Marked.Route.Follow.coefficient_centres w p f v hu

include w p f v in
example :
    locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) = ∅ ↔
      locus D.ideal (n+1) = ∅ := Marked.Route.Follow.coefficient_empty w p f v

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

example (u : r.Unrestricted) (f : r.Follow A m D)
    (a : Clears D m (π.val.base ⁻¹' K) d) : Clears A m K (k+d) := Clears.prepend u f a

example (v : Marked.Equivalent A n B m) (a : Clears A n K k) :
    Clears B m K k := Clears.congr v a

example (w : Contact h A n M)
    (g : Clears ((A.coefficient h n).pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K k := w.clears g

include c

example (p : t.Unrestricted)
    (f : t.Follow (C.pull M.ideal.inclusionMap) (factorial (n+1)) P) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Marked.Route π k) (D : Marked.FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧
        π.val.base '' locus D.ideal (n+1) =
          M.ideal.inclusionMap.val.base '' (q.val.base '' locus P.ideal (factorial (n+1))) :=
  c.lift_image p f

example (g : Clears (C.pull M.ideal.inclusionMap) (factorial (n+1))
    (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K k := c.clears g

example (g : Clears (C.pull M.ideal.inclusionMap) (factorial (n+1)) univ k) :
    Clears A (n+1) univ k := c.global g

example (d : locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)) = univ) :
    Clears A (n+1) univ 1 := c.full d

example (g : Clears (C.pull M.ideal.inclusionMap) (factorial (n+1)) univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Marked.Route π k) (D : Marked.FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n :=
  c.order_drop g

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

example (w : Contact h A n M) :
    CoefficientTransform A n M (A.coefficient h n) := CoefficientTransform.start w

include c

example : IsComplexManifold M.ideal.object := c.space

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    CoefficientTransform (A.pull i) n (M.pull i) (C.pull i) := c.restrict i

example (w : Smooth M.ideal.object V) :
    AlongCenter (C.pull M.ideal.inclusionMap).ideal V (factorial (n+1)) ↔
      AlongCenter A.ideal (M.ideal.inclusionMap.val.base '' V) (n+1) := c.centre w

example (w : Smooth M.ideal.object V) (hw : Dense Vᶜ)
    (u : AlongCenter (C.pull M.ideal.inclusionMap).ideal V (factorial (n+1))) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (b : Stage π (M.ideal.inclusionMap.val.base '' V))
      (a : AlongCenter A.ideal (M.ideal.inclusionMap.val.base '' V) (n+1))
      (N E : Marked.FiniteIdeal T) (q : N.ideal.object ⟶ M.ideal.object) (t : Stage q V),
      CoefficientTransform (A.up b a) n N E ∧
      q ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π ∧
      E.pull N.ideal.inclusionMap = (C.pull M.ideal.inclusionMap).up t u :=
  c.lift w hw u

example (a : AlongCenter A.ideal Z (n+1)) (v : IsClosed (M.ideal.support \ Z)) :
    locus (A.up b a).ideal (n+1) = π.val.base ⁻¹' (locus A.ideal (n+1) \ Z) :=
  c.remove_open b a v

example (d : locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)) = univ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (t : Stage π M.ideal.support)
      (a : AlongCenter A.ideal M.ideal.support (n+1)), locus (A.up t a).ideal (n+1) = ∅ :=
  c.clear_full d

end
end Example3
