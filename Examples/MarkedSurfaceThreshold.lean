import ANNS.ChapterIII.MarkedSurfaceThreshold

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

example (v : IsClopen W) : AnalyticSubset R W := analytic_clopen v

include h

example (w : AnalyticSubset R W) : IsClopen (interior W) := open_part h w

example (hn : 0 < n) : x ∈ interior (locus A.ideal n) ↔ A.atPoint x = ⊥ :=
  interior_iff_bot h hn

example (a : Contact h A n M) (v : ∀ x ∈ K, ModeledAt R x 1) :
    Clears A (n+1) K 1 := a.dimension_one v

example (a : Contact h A n M)
    (u : ClearsBoundary ((A.coefficient h n).pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K (k+1) := a.clear_more u

include hc

example (hn : 0 < n) : ∃ k, BoundaryBound A n K k := boundary_bound h hc A hn

example (hd : ∀ x, localDim R x ≤ 1) (hn : 0 < n) :
    ∃ k, ClearsBoundary A n K k := curve_bound h hd hc A hn

example (hd : ∀ x, localDim R x ≤ 1) (ha : Dense A.ideal.supportᶜ) (hn : 0 < n) :
    ∃ k, Clears A n K k := curve_clears h hd hc ha hn

example (hd : ∀ x, localDim R x ≤ 2) (w : Contact h A n M) :
    ∃ k, Clears A (n+1) K (k+1) := w.low_dimension hd hc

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

variable {i : S ⟶ R} {J₀ : Set S.space}

example (p : r.Unrestricted) : IsProperMap π.val.base := Marked.Route.proper p

example (a : Clears A n K k) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Clears (A.pull i) n (i.val.base ⁻¹' K) k := a.restrict i

example [LocallyRingedSpace.IsOpenImmersion i.val] (v : FullBound (A.pull i) n J₀ k) :
    FullBound A n (i.val.base '' J₀) k := FullBound.of_open i v

example (v : Marked.Equivalent A n B m) (a : ClearsFull A n K k) :
    ClearsFull B m K k := ClearsFull.congr v a

include h

include r in
example : localDim T y = localDim R (π.val.base y) := r.localDim h y

example (a : Clears A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧ Clears (A.pull (inclusion R U)) n univ k := a.on_open h

example (a : ClearsFull A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧ ClearsFull (A.pull (inclusion R U)) n univ k := a.on_open h

example (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (v : FullBound A n K k)
    (w : ∀ {T : LocRingSpC} {π : T ⟶ R} {d : ℕ} (r : Marked.Route π d) {D : Marked.FiniteIdeal T},
      r.Unrestricted → r.FullCentres A n D → Smooth T (locus D.ideal n)) :
    ClearsFull A n K k := v.realize h hd hn w

include hc in
example (v : ∀ x ∈ K, ∃ k, ∀ᶠ y in nhds x, FullBound A n {y} k) :
    ∃ k, FullBound A n K k := FullBound.compact h hc v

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

variable {i : S ⟶ R} {J₀ : Set S.space}

variable (hd : ∀ x, localDim R x ≤ 2) (a₀ : MaximalOrder A.ideal (n+1))

include c in
example : Smooth R (locus A.ideal (n+1)) ↔
    Smooth M.ideal.object (locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1))) :=
  c.smooth_iff

include c in
example (v : Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ)
    (g : FullBound (C.pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : FullBound A (n+1) K k := c.full_bound v g

include h

example (o : SurfaceDescent.HasOrder (A.atPoint x) (n+1)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (y : T.space) (N E : Marked.FiniteIdeal T), i.val.base y = x ∧ ContactChart (A.pull i) n N E :=
  contact_chart h o

include a₀

example (a : ClearsFull A (n+1) univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Marked.Route π k) (D : Marked.FiniteIdeal T),
      r.Unrestricted ∧ r.FullCentres A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n :=
  a.lower h a₀

include hd

example : Smooth R (locus A.ideal (n+1)) := a₀.surface_smooth h hd

include hc

example : ∃ k, FullBound A (n+1) K k := a₀.surface_bound h hd hc

example : ∃ k, ClearsFull A (n+1) K k := a₀.surface_full h hd hc

example : ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
    ClearsFull (A.pull (inclusion R U)) (n+1) univ k := a₀.surface_near h hd hc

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
open Monomial Marked.Threshold
open scoped Classical
variable {ι : Type} [Fintype ι] {D : ι → Set R.space} (w : Boundary D)
    {C : Finset ι} (u : ι → ℕ) (hm : 0 < m)

include hm in
example (E : Faces ι) : ∃ k, Threshold.Schedule E u m k := Threshold.schedule E u hm

include hm in
example : ∃ k, ∀ {S : LocRingSpC} {F : ι → Set S.space} (t : Boundary F),
    ClearsWith t (Threshold.single t u) m univ k := resolve_uniform u hm

example (s : Threshold.Schedule (faces D) u m k)
    (p : 0 < m) : ClearsWith w (Threshold.single w u) m univ k :=
  s.execute p (Subset.refl _) w

example : HasOrder ((Threshold.single w u).atPoint x) (∑ i ∈ active D x, u i) :=
  single_order w u x

example : x ∈ locus (Threshold.single w u).ideal m ↔ m ≤ ∑ i ∈ active D x, u i :=
  Threshold.test w u x m

example (v : m ≤ ∑ i ∈ C, u i) :
    stratum D C ⊆ locus (Threshold.single w u).ideal m := high w v

example (hc : C.Nonempty) (v : m ≤ ∑ i ∈ C, u i) (b : Stage π (stratum D C)) :
    (Threshold.single w u).up b (Threshold.along w hc v) =
      Threshold.single (w.up hc b) (divideAt C u m) :=
  Threshold.transform w hc b v

example (hc : C.Nonempty) (b : Stage π (stratum D C)) :
    Preserves π w (w.up hc b) := Preserves.stratum_step w hc b

include hm in
example : ∃ k, ClearsWith w (Threshold.single w u) m univ k := Threshold.resolve w u hm

include hm in
example (e : ∀ x, A.atPoint x = term D x u) :
    ∃ k, ClearsWith w A m univ k := resolve_presented w e hm

example (a : ClearsWith w A m K k) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ClearsWith (w.restrict (inclusion R U)) (A.pull (inclusion R U)) m univ k := a.on_open

end
end Example3
