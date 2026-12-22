import ANNS.ChapterIII.ContactSequenceTheorem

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

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)



open Monomial
variable {f f' : S ⟶ T} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}
    {H₂ C₁ : Marked.FiniteIdeal T}

example [LocallyRingedSpace.IsOpenImmersion f.val] [LocallyRingedSpace.IsOpenImmersion f'.val]
    (v : (f ≫ π).val.base ⁻¹' Z = (f' ≫ π).val.base ⁻¹' Z)
    (w : inverse (f ≫ π) ℱ = inverse (f' ≫ π) ℱ) :
    inverse f (after π ℱ Z) = inverse f' (after π ℱ Z) :=
  same_after v w

include h in
example (c : EquationChange A C B M H₁ ℱ (π.val.base y))
    (a : r.Follow A n D) (u : r.Follow C m C₁) (w : r.Follow B 1 E)
    (p : r.Follow M 1 N) (q : r.Follow H₁ 1 H₂)
    (hy : y ∈ E.ideal.support) :
    Nonempty (EquationChange D C₁ E N H₂ (r.family ℱ) y) := by
  obtain ⟨c',_⟩ := c.sequence h a u w p q hy
  exact ⟨c'⟩

example (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (u : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1)) :
    ∃ P F E N N' : Marked.FiniteIdeal T,
      Equivalent D (n+1) P (n+1) ∧ CoefficientTransform P n N F ∧
      CoefficientTransform P n N' F ∧ Nonempty (EquationChange P F E N N' (r.family ℱ) y) := by
  obtain ⟨P,F,E,N,N',_,_,_,_,_,e,p,q,_,c',_⟩ := v.change_after w b b' u hy
  exact ⟨P,F,E,N,N',e,p,q,⟨c'⟩⟩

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

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)


variable {f f' : S ⟶ T} (g : Route f' d) (u : r.Follow A (n+1) D)
    {Q₀ : Ideal (LocalRing S z)} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}

include h b g in
example (v : Q₀ ≤ maximalIdeal (LocalRing S z))
    (e : CongruentAt (f ≫ π) (f' ≫ π) z ((extendIdeal f (exceptional π Z)).atPoint z * Q₀)) :
    CongruentAt f f' z Q₀ := e.blow h b g v

include h b g in
example (a : AlongCenter A.ideal Z 1)
    (e : AgreeOn (f ≫ π) (f' ≫ π) (A.pull (f ≫ π))) :
    AgreeOn f f' ((A.up b a).pull f) := e.control h b g a

include h g in
example (a : r.Follow A 1 D) (e : AgreeOn (f ≫ π) (f' ≫ π) (A.pull (f ≫ π))) :
    AgreeOn f f' (D.pull f) := e.sequence h a g

include h g u in
example (e : AgreeOn (f ≫ π) (f' ≫ π) ((A.derived h n).pull (f ≫ π))) :
    AgreeOn f f' ((D.derived (r.manifold h) n).pull f) := e.derivative h u g

include h g u in
example (e : AgreeOn (f ≫ π) (f' ≫ π) ((A.derived h n).pull (f ≫ π))) :
    Set.EqOn f.val.base f'.val.base (f.val.base ⁻¹' locus D.ideal (n+1)) :=
  e.fixed_locus h u g

variable [LocallyRingedSpace.IsOpenImmersion f.val] [LocallyRingedSpace.IsOpenImmersion f'.val]
    (c : EquationChange B C (A.derived h n) M H₁ ℱ x)
    (q : S ⟶ c.space) (v : f ≫ π = q ≫ c.left) (w : f' ≫ π = q ≫ c.right)

include u v w in
example (p : Y ⊆ locus D.ideal (n+1)) :
    f.val.base ⁻¹' Y = f'.val.base ⁻¹' Y ∧ Set.EqOn f.val.base f'.val.base (f.val.base ⁻¹' Y) :=
  c.same_centers u q v w p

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

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)


open Monomial StrictBlowup.Adapted ANNS.ChapterIII.ComplexTangent
open scoped nonZeroDivisors
attribute [local instance] Form.immersion Panel.immersion
variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O}
    {p : ι} {l : Set ι} {s t t' : ι → O}

example {a b r w : O} (v : J₀ ≤ maximalIdeal O)
    (e : a-b ∈ Ideal.span {a} * J₀) (u : a*r-w ∈ Ideal.span {a} * J₀) :
    ∃ q, w = b*q ∧ r-q ∈ J₀ := correct_ratio v e u

example (a : RatioSystem p l s t) (v : J₀ ≤ maximalIdeal O)
    (e : ∀ i, t i - t' i ∈ Ideal.span {s p} * J₀) :
    ∃ w, RatioSystem p l w t' ∧ ∀ i, s i - w i ∈ J₀ := a.correct v e

variable {a : Form R Z x m (n+1)} (c : Panel π y a)
    [LocallyRingedSpace.IsOpenImmersion ρ.val]

example (q : c.dom) : RatioSystem c.key (ratioSlots c)
    q.val (show a.domain from c.down.val.base q).val := panel_values c q

example (q : c.dom) : RatioSystem c.key (ratioSlots c)
    (variableGerm q) (Pullback.sharp c.down q ∘ variableGerm (Ω := a.domain)
      (c.down.val.base q)) := panel_germs c q

example (v : (ρ ≫ π).val.base z = a.map.val.base (c.down.val.base c.p))
    (g : IsComplexSpace S) (h₀ : Over π Z)
    (u : Fin (m+(n+1)) → LocalRing S z)
    (r : RatioSystem c.key (ratioSlots c) u
      (chartTuple (ρ ≫ π) z a.map (c.down.val.base c.p) v))
    (e : ∀ j, S.germValue z (u j) = c.p.val j) :
    c.map.val.base c.p = ρ.val.base z :=
  recognize_panel c h₀ g v u r e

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

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)



open Monomial
variable {f f' : S ⟶ T} {H₁ : Marked.FiniteIdeal R} {ℱ : ι → Set R.space}
    {H₂ C₁ : Marked.FiniteIdeal T}


variable (c : EquationChange A C B M H₁ ℱ x)

example : Nonempty (SliceChange c) := c.slice

example (s : SliceChange c) (d : ℕ) :
    s.left.val.base ⁻¹' locus (C.pull M.ideal.inclusionMap).ideal d =
      s.right.val.base ⁻¹' locus (C.pull H₁.ideal.inclusionMap).ideal d :=
  s.order d

example (s : SliceChange c) (w : Z ⊆ B.ideal.support) :
    s.left.val.base ⁻¹' (M.ideal.inclusionMap.val.base ⁻¹' Z) =
      s.right.val.base ⁻¹' (H₁.ideal.inclusionMap.val.base ⁻¹' Z) :=
  (s.matched w).1

example (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (u : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1))
    (z₁ : N.ideal.object.space) (z₂ : H₂.ideal.object.space)
    (h₁ : N.ideal.inclusionMap.val.base z₁ = y) (h₂ : H₂.ideal.inclusionMap.val.base z₂ = y)
    (p : r.Follow M 1 N) (p' : r.Follow H₁ 1 H₂)
    (f : r.Follow ((A.homogenize h n).coefficient h n) (factorial (n+1)) C₁)
    (a : N.ideal.object ⟶ M.ideal.object) (d : H₂.ideal.object ⟶ H₁.ideal.object)
    (e : a ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π)
    (e' : d ≫ H₁.ideal.inclusionMap = H₂.ideal.inclusionMap ≫ π) :
    ∃ (L : LocRingSpC) (l : L ⟶ N.ideal.object) (j : L ⟶ H₂.ideal.object) (o : L.space),
      LocallyRingedSpace.IsOpenImmersion l.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
      l.val.base o = z₁ ∧ j.val.base o = z₂ ∧
      (C₁.pull N.ideal.inclusionMap).pull l = (C₁.pull H₂.ideal.inclusionMap).pull j := by
  obtain ⟨_,_,L,l,j,o,_,hl,hj,t,t',_,_,eq,_⟩ :=
    v.over_slices w b b' u hy z₁ z₂ h₁ h₂ p p' f a d e e'
  exact ⟨L,l,j,o,hl,hj,t,t',eq⟩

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

variable {φ ψ χ : T ⟶ R} {ρ : S ⟶ T} {z : S.space} {Q : Ideal (LocalRing T y)}
    {ι : Type} [Fintype ι]


open scoped Topology
variable (ht : IsComplexManifold T)


open ANNS.ChapterIII.ComplexTangent
variable {Ω : Opens (H m)} {u v : LocalRing R x}
    (f : model Ω ⟶ T) (p : Ω) (a₀ : model Ω ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion a₀.val]

example : valueNear u x = R.germValue x u := valueNear_at u

include h in
example : ContinuousAt (valueNear u) x := valueNear_continuous (example_2_31_i h) u

example : ∀ᶠ z in 𝓝 x, valueNear (u * v) z = valueNear u z * valueNear v z :=
  valueNear_mul u v

example (e : φ.val.base y = x) :
    ∀ᶠ z in 𝓝 y, valueNear (pointMap φ y e u) z = valueNear u (φ.val.base z) :=
  valueNear_map φ y e u

example (e : φ.val.base y = x) (t : x ∈ imageOpen a₀ ⊤) :
    ∀ᶠ z in 𝓝 y, ∃ q : Ω, a₀.val.base q = φ.val.base z ∧
      valueVector (fun j => pointMap φ y e (chartGerm a₀ x t j)) z = q.val :=
  valueNear_mapped_chart e t

example (h₀ : Over π Z) [LocallyRingedSpace.IsOpenImmersion ρ.val] (s : S.space → H m)
    (v : Tendsto s (𝓝 z) (𝓝 p.val))
    (e : ∀ᶠ w in 𝓝 z, ∃ q : Ω, s w = q.val ∧
      π.val.base (f.val.base q) = π.val.base (ρ.val.base w)) :
    f.val.base p = ρ.val.base z := chart_limit_over h₀ f p ρ s v e

end
end Example4
