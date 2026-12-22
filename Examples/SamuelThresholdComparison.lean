import ANNS.ChapterIII.SamuelThresholdComparison

section Example0
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}
variable {J : Ideal B} {ε : B} {g : Multiset ι → B} {w : Transport β ι} {f : A →+* B}

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι] (W : Samuel.Axes β ι)
    {N : Set (Multiset ι)}

example : Module.finrank ℂ (Samuel.Box N k) = weightedCount ι (counts N) k :=
  box_dimension N k

include W

example (a : Columns w J N k)
    (l : Samuel.Window ι (counts N) k) (r : Realized ι (profile β J)) :
    AtLeast (profile β J) (counts N) := a.minimum W l r

example (a : Columns w J N k)
    (d : ∀ i, i ≤ k → profile β J i ≤ counts N i)
    (u : g ∈ w.space J) (t : ∀ s : Positions N k, g s.val.val = 0) :
    Weight (maximalIdeal B) (k+1) g := a.restore W d u t

example (a : Columns w J N k)
    (d : ∀ i, i ≤ k → profile β J i ≤ counts N i)
    (u : g ∈ w.space J) (p : Positions N k)
    (t : ∀ s : Positions N k, g s.val.val = if s = p then 1 else 0) :
    Weight (maximalIdeal B) p.val.val.card g := a.column_weight W d u p t

end
end Example0

section Example1
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [Fintype ι] {N : Set (Multiset ι)} {H : ℕ → ℕ}

example (h : m ≤ k) : below (fun j : Positions N k => (slot j).card) m = counts N m :=
  slot_below N h

example : required (counts N) k (Fintype.card (Positions N k)+1) =
    (∑ j : Positions N k, (slot j).card) + (k+1) :=
  required_plus N k

example (h : m ≤ k) (l : ∀ i, i < m → H i = counts N i) (r : H m < counts N m) :
    (∑ j : Positions N m, (slot j).card) <
      required H k (Fintype.card (Positions N m)) := required_improve h l r

end
end Example1

section Example2
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
    {w : Samuel.Axes α ι} {I : Ideal A} {L J : Ideal B} {f : A →+* B}
    {ε b : B} {H : ℕ → ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → Multiset ι} {z : σ → A}

example (r : Samuel.Square w I H k p z) (i j : σ) :
    w.normalized p z j (p i) = if i = j then 1 else 0 :=
  w.normalized_slot r.unit i j

example (r : Samuel.Square w I H k p z) (a : A) (i : σ) :
    w.residueColumn p z a (p i) = 0 :=
  w.residue_slot r.unit a i

example (r : Samuel.Square w I H k p z) (t : Threshold w I H k f ε L)
    (j : σ) (s : Multiset ι) :
    Clears ε L (p j).card s.card (f (w.normalized p z j s)) :=
  r.entry_bound t j s

example (r : Samuel.Square w I H k p z) (t : Threshold w I H k f ε L)
    {a : A} (ha : a ∈ I) (s : Multiset ι) :
    Clears ε L (k+1) s.card (f (w.residueColumn p z a s)) :=
  r.remainder_bound t ha s

end
end Example2

section Example3
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] [IsLocalRing B]
    {w : Samuel.Axes α ι} {I : Ideal A} {L J : Ideal B} {f : A →+* B}
    {ε b : B} {H : ℕ → ℕ}


variable (W : Samuel.Axes β ι) (o : MonomialOrder ι)
    (a : Passage α β f I J ε) (t : Threshold w I H k f ε L)
include a t

omit [IsLocalRing B] in
example {w₀ : Samuel.Transport β ι} (l : Lifts w f ε w₀)
    (e : ∀ i, i ≤ k → H i = profile α I i) :
    Columns w₀ J (w.diagram o I) k :=
  a.columns l t e o

include W o

example [IsNoetherianRing B] (b₀ : AtLeast (profile α I) H) (l : Window ι H k) :
    AtLeast (profile β J) H :=
  a.minimum W t b₀ l o

example [IsNoetherianRing B] (b₀ : AtLeast (profile α I) H) (l : Window ι H k)
    (e : profile β J ≠ H) : Better (profile β J) H :=
  (a.minimum W t b₀ l o).improve e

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
variable {S L : LocRingSpC} {I : DefiningIdeal R} 


open TopologicalSpace Filter
open Resolution.Marked
attribute [local instance] OpenLift.incl_open
variable {J F : DefiningIdeal R} {Z : Set R.space} {d m k : ℕ}

open SurfaceDescent.Curve
variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)

open SurfaceDescent
variable {A B : Marked.FiniteIdeal R} {K : Set R.space}

open StrictBlowup.RegularCenter

open AnalyticGeometry.Codimension Crossings
variable {Γ : Comparisons R}


open Reduction Monomial.Separation
variable {D : Marked.FiniteIdeal T} {r : Marked.Route π k}
    {W : Set A.carrierSpace.space}


variable {ρ : S ⟶ T} {l : L ⟶ R} {q : S ⟶ L} {o : L.space} {X : Set T.space}


variable {G : Marked.FiniteIdeal S} {α : S ⟶ R}
  {p : A.carrierSpace ⟶ T} {q' : G.carrierSpace ⟶ L}
  {g : G.carrierSpace ⟶ A.carrierSpace} {β : L ⟶ T}




variable {x₀ : A.carrierSpace.space}


variable {b : Stage π Z}

open Marked.Samuel
example (g : IsComplexManifold R) :
    HasLiftAt π (r.exceptionalProduct g).ideal y := route_lift r g y

example (g : IsComplexManifold R) (a : StrictData (A.pull π) D (r.exceptionalProduct g))
    (j : y ∉ (r.exceptionalProduct g).ideal.support) :
    ranks D y = ranks A (π.val.base y) := profile_outside g a j

example (g : IsComplexManifold R) (a : StrictData (A.pull π) D (r.exceptionalProduct g)) :
    ∃ ε : LocalRing T y, (r.exceptionalProduct g).atPoint y = Ideal.span {ε} ∧
      Passage (Curve.constants R (π.val.base y)) (Curve.constants T y) (Pullback.sharp π y)
        (A.atPoint (π.val.base y)) (D.atPoint y) ε := passage_at g a y

example (g : IsComplexManifold R) (v : r.Follow A n D) (ε : LocalRing T y)
    (e : (r.exceptionalProduct g).atPoint y = Ideal.span {ε}) :
    Ideal.map (Pullback.sharp π y) (A.atPoint (π.val.base y)) =
      Ideal.span {ε^n} * D.atPoint y := controlled_at g v y e

end
end Example4

section Example5
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] [IsLocalRing B]
    {w : Samuel.Axes α ι} {I : Ideal A} {L J : Ideal B} {f : A →+* B}
    {ε b : B} {H : ℕ → ℕ}

example (a : ε ∈ B⁰) :
    Clears ε L n m b ↔ ∃ c ∈ L^(n-m), ε^n * c = ε^m * b :=
  ⟨Clears.divide,fun ⟨_,hc,e⟩ => Clears.of_divide a hc e⟩

example (o : MonomialOrder ι) (t : Threshold w I H k f ε ⊤)
    (p : AtLeast (profile α I) H) (h : ε ∈ maximalIdeal B) :
    ∀ d, d ≤ k → H d = profile α I d :=
  Threshold.origin t o p (Or.inl h)

example [IsNoetherianRing B] (W : Samuel.Axes β ι) (o : MonomialOrder ι)
    (h : Passage α β f I J ε) (t : Threshold w I H k f ε (maximalIdeal B))
    (p : AtLeast (profile α I) H) (s : IsUnit ε) (l : 1 ≤ k) (e : H 1 = 0) :
    J ≤ maximalIdeal B ^ 2 :=
  h.order_away W t o p s l e

end
end Example5

section Example6
open IsLocalRing
open scoped Classical nonZeroDivisors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open SurfaceDescent.Curve Marked Marked.Samuel
noncomputable section
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {ι : Type} {m k n : ℕ}
variable {J : Ideal B} {ε : B} {g : Multiset ι → B} {w : Transport β ι} {f : A →+* B}

example : Weight J k g ↔ Weight J k (w.probe g) := w.weight_iff J k g

example : Weight J (k+1) g ↔
    ∀ s : Cut ι k, w.probe g s.val ∈ J ^ (k-s.val.card+1) := w.probes J k g

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι] (W : Samuel.Axes β ι)

example : Module.finrank ℂ (Samples W J k) = weightedCount ι (profile β J) k :=
  sample_dimension W J k

example (u : w.space J) :
    Transport.observe W k u = 0 ↔ Weight (maximalIdeal B) (k+1) u.val :=
  Transport.observe_zero W k u

end
end Example6
