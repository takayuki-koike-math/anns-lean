import ANNS.ChapterIII.MarkedAdaptedTheorem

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

open Monomial Marked.Threshold 
open scoped Classical
variable {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (v : Boundary ℱ) (u : ι → ℕ)
    (hn : 0 < n) (hm : 0 < m)
variable {g : IsComplexManifold R}
variable {σ : Type} [Fintype σ] {ℰ : σ → Set T.space} (w : Boundary ℰ) (e : σ → ℕ)
open Components
variable {δ : Dimension.Value} (w₀ : MaximalCase δ) (hd : ∀ x, localDim R x ≤ δ)

open Crossings
variable {W₁ : Set R.space}

variable (hd₂ : ∀ x, localDim R x ≤ 2) (z : Simple R Z)
variable (a₀ : MaximalOrder A.ideal n) (j : S ⟶ R)
variable [LocallyRingedSpace.IsOpenImmersion j.val]

open scoped Topology

variable (hd₃ : ∀ x, localDim R x ≤ 3)

variable {Λ : List (Marked.FiniteIdeal R)} (a₁ : SimpleEquation M)
    (u₁ : SmoothFlag Λ) (hl : Λ ≠ []) (he : ∀ U ∈ Λ, SimpleEquation U)
    (hf : ∀ x, localDim R x ≤ ↑(2+Λ.length))


open IdentityGluing
variable (hs : locus A.ideal n ⊆ range j.val.base) {q' : L ⟶ S}
    {t' : Marked.Route q' k} {H : Marked.FiniteIdeal L}

variable {Q : Set R.space} (hq : IsCompact Q)
    (wf : MaximalOrder A.ideal (n+1)) (vf : (locus A.ideal (n+1)).Finite)
    (hdf : ∀ x ∈ locus A.ideal (n+1), localDim R x ≤ 3)

variable (u : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest h A n x)
   (v₀ : ∀ x ∈ locus A.ideal (n+1), RankTest h A n x)
   (y₀ : x ∈ locus A.ideal (n+1))

variable (aa : PointTail A n) (red : ContactReduction A n)
    (a₂ : ContactChart A n M C)

variable (ur : AdaptedResolution Z A n K) (zl : Labelled R Z)
    (inv : Modules.Invertible M.ideal.asModule) (sub : M.ideal.support ⊆ Z)
    (ls : selected ℱ Finset.univ ⊆ Z)

include ur h in
example : CleanNear h ∅ A n K := ur.clean h

include ur v ls in
example : CleanNear v.manifold (selected ℱ Finset.univ) A n K := ur.labelled v ls

include ur zl in
example : CleanNear zl.simple.1.1.1 Z A n K := zl.realize ur

include h in
example (p : AdaptedResolution Z A 1 K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict A.ideal U) π :=
  p.log h

include ur in
example (w : Equivalent A n B m) : AdaptedResolution Z B m K := ur.congr w

include ur zl h hc in
example (d : Dominates A n B m) (w : AdaptedResolution.Continue h Z A n B m K) :
    AdaptedResolution Z B m K := ur.bind h zl hc d w

include v hn in
example (u : ι → ℕ) : AdaptedResolution (selected ℱ Finset.univ) (Marked.Threshold.single v u) n K :=
  adapted_monomial v u hn Subset.rfl

include z inv sub hc hn in
example : AdaptedResolution Z M n K := AdaptedResolution.supported z inv sub hc hn

include zl inv sub hc hn in
example (w : ResidualBound (M*B) n B 0) : AdaptedResolution Z (M*B) n K :=
  w.adapted_zero zl inv sub hc hn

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

open Monomial Marked.Threshold 
open scoped Classical
variable {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (v : Boundary ℱ) (u : ι → ℕ)
    (hn : 0 < n) (hm : 0 < m)
variable {g : IsComplexManifold R}
variable {σ : Type} [Fintype σ] {ℰ : σ → Set T.space} (w : Boundary ℰ) (e : σ → ℕ)
open Components
variable {δ : Dimension.Value} (w₀ : MaximalCase δ) (hd : ∀ x, localDim R x ≤ δ)

open Crossings
variable {W₁ : Set R.space}

variable (hd₂ : ∀ x, localDim R x ≤ 2) (z : Simple R Z)
variable (a₀ : MaximalOrder A.ideal n) (j : S ⟶ R)
variable [LocallyRingedSpace.IsOpenImmersion j.val]

open scoped Topology

variable (hd₃ : ∀ x, localDim R x ≤ 3)

variable {Λ : List (Marked.FiniteIdeal R)} (a₁ : SimpleEquation M)
    (u₁ : SmoothFlag Λ) (hl : Λ ≠ []) (he : ∀ U ∈ Λ, SimpleEquation U)
    (hf : ∀ x, localDim R x ≤ ↑(2+Λ.length))


open IdentityGluing
variable (hs : locus A.ideal n ⊆ range j.val.base) {q' : L ⟶ S}
    {t' : Marked.Route q' k} {H : Marked.FiniteIdeal L}

variable {Q : Set R.space} (hq : IsCompact Q)
    (wf : MaximalOrder A.ideal (n+1)) (vf : (locus A.ideal (n+1)).Finite)
    (hdf : ∀ x ∈ locus A.ideal (n+1), localDim R x ≤ 3)

variable (u : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest h A n x)
   (v₀ : ∀ x ∈ locus A.ideal (n+1), RankTest h A n x)
   (y₀ : x ∈ locus A.ideal (n+1))

variable (aa : PointTail A n) (red : ContactReduction A n)
    (a₂ : ContactChart A n M C)

variable (ur : AdaptedResolution Z A n K) (zl : Labelled R Z)
    (inv : Modules.Invertible M.ideal.asModule) (sub : M.ideal.support ⊆ Z)
    (ls : selected ℱ Finset.univ ⊆ Z)

variable (wm : AdaptedMaximal δ) (nz : ∀ x ∈ K, A.atPoint x ≠ ⊥)

include wm zl hd hc hn inv sub in
example (a : ResidualBound (M*B) n B d) : AdaptedResolution Z (M*B) n K :=
  AdaptedMaximal.residual wm zl hd hc hn a inv sub

include wm zl hd hc hn in
example (a : MaximalOrder A.ideal d) : AdaptedResolution Z A n K :=
  AdaptedMaximal.bounded wm zl hd hc hn a

include wm z hd hc hn nz in
example : AdaptedResolution Z A n K := AdaptedMaximal.marked wm z hd hc hn nz

include wm in
example : CleanMaximal δ := AdaptedMaximal.simple wm

example (w : ∀ d : ℕ, AdaptedMaximal d) : AdaptedMaximal ⊤ :=
  AdaptedMaximal.all_dimensions w

include wm h hd hc in
example (hi : I.IsCoherent) (hnz : NonzeroOnComponents I) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  AdaptedMaximal.theorem_2_71 wm h hd hi hnz hc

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

open Monomial Marked.Threshold 
open scoped Classical
variable {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (v : Boundary ℱ) (u : ι → ℕ)
    (hn : 0 < n) (hm : 0 < m)
variable {g : IsComplexManifold R}
variable {σ : Type} [Fintype σ] {ℰ : σ → Set T.space} (w : Boundary ℰ) (e : σ → ℕ)
open Components
variable {δ : Dimension.Value} (w₀ : MaximalCase δ) (hd : ∀ x, localDim R x ≤ δ)

open Crossings
variable {W₁ : Set R.space}

variable (hd₂ : ∀ x, localDim R x ≤ 2) (z : Simple R Z)
variable (a₀ : MaximalOrder A.ideal n) (j : S ⟶ R)
variable [LocallyRingedSpace.IsOpenImmersion j.val]

open scoped Topology

variable (hd₃ : ∀ x, localDim R x ≤ 3)

variable {Λ : List (Marked.FiniteIdeal R)} (a₁ : SimpleEquation M)
    (u₁ : SmoothFlag Λ) (hl : Λ ≠ []) (he : ∀ U ∈ Λ, SimpleEquation U)
    (hf : ∀ x, localDim R x ≤ ↑(2+Λ.length))


open IdentityGluing
variable (hs : locus A.ideal n ⊆ range j.val.base) {q' : L ⟶ S}
    {t' : Marked.Route q' k} {H : Marked.FiniteIdeal L}

variable {Q : Set R.space} (hq : IsCompact Q)
    (wf : MaximalOrder A.ideal (n+1)) (vf : (locus A.ideal (n+1)).Finite)
    (hdf : ∀ x ∈ locus A.ideal (n+1), localDim R x ≤ 3)

variable (u : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest h A n x)
   (v₀ : ∀ x ∈ locus A.ideal (n+1), RankTest h A n x)
   (y₀ : x ∈ locus A.ideal (n+1))

variable (aa : PointTail A n) (red : ContactReduction A n)
    (a₂ : ContactChart A n M C)

variable (ur : AdaptedResolution Z A n K) (zl : Labelled R Z)
    (inv : Modules.Invertible M.ideal.asModule) (sub : M.ideal.support ⊆ Z)
    (ls : selected ℱ Finset.univ ⊆ Z)

variable (nz : ∀ x ∈ K, A.atPoint x ≠ ⊥)

example : AdaptedMaximal 2 := adapted_two

include h z hc hd₂ a₁ in
example : AdaptedResolution Z M 1 K := a₁.adapted_surface h hd₂ z hc

include zl hd₂ hc hn a₀ in
example : AdaptedResolution Z A n K := adapted_two zl hd₂ hc hn a₀

include z hd₂ hc hn nz in
example : AdaptedResolution Z A n K := adapted_surface z hd₂ hc hn nz

include v hd₂ hc hn nz in
example : CleanNear v.manifold (selected ℱ Finset.univ) A n K :=
  (adapted_surface (v.simple _) hd₂ hc hn nz).labelled v Subset.rfl

include z hd₂ hc nz in
example : ∃ U : Opens R.space, K ⊆ U ∧
    ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      LogResolution (Resolution.restrict A.ideal U) π :=
  (adapted_surface z hd₂ hc (by decide : 0 < 1) nz).log z.1.1.1

include h hd₂ hc in
example (hi : I.IsCoherent) (hnz : NonzeroOnComponents I) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  AdaptedMaximal.theorem_2_71 (δ := 2) adapted_two h hd₂ hi hnz hc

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
variable {q : L ⟶ M.ideal.object} {P : Marked.FiniteIdeal L} {t : Marked.Route q k}

open Dimension
variable (hc : IsCompact K)

open Monomial Marked.Threshold 
open scoped Classical
variable {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (v : Boundary ℱ) (u : ι → ℕ)
    (hn : 0 < n) (hm : 0 < m)
variable {g : IsComplexManifold R}
variable {σ : Type} [Fintype σ] {ℰ : σ → Set T.space} (w : Boundary ℰ) (e : σ → ℕ)
open Components
variable {δ : Dimension.Value} (w₀ : MaximalCase δ) (hd : ∀ x, localDim R x ≤ δ)

open Crossings
variable {W₁ : Set R.space}

variable (hd₂ : ∀ x, localDim R x ≤ 2) (z : Simple R Z)
variable (a₀ : MaximalOrder A.ideal n) (j : S ⟶ R)
variable [LocallyRingedSpace.IsOpenImmersion j.val]

open scoped Topology

variable (hd₃ : ∀ x, localDim R x ≤ 3)

variable {Λ : List (Marked.FiniteIdeal R)} (a₁ : SimpleEquation M)
    (u₁ : SmoothFlag Λ) (hl : Λ ≠ []) (he : ∀ U ∈ Λ, SimpleEquation U)
    (hf : ∀ x, localDim R x ≤ ↑(2+Λ.length))


open IdentityGluing
variable (hs : locus A.ideal n ⊆ range j.val.base) {q' : L ⟶ S}
    {t' : Marked.Route q' k} {H : Marked.FiniteIdeal L}

variable {Q : Set R.space} (hq : IsCompact Q)
    (wf : MaximalOrder A.ideal (n+1)) (vf : (locus A.ideal (n+1)).Finite)
    (hdf : ∀ x ∈ locus A.ideal (n+1), localDim R x ≤ 3)

variable (u : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest h A n x)
   (v₀ : ∀ x ∈ locus A.ideal (n+1), RankTest h A n x)
   (y₀ : x ∈ locus A.ideal (n+1))

variable (aa : PointTail A n) (red : ContactReduction A n)
    (a₂ : ContactChart A n M C)

variable (ur : AdaptedResolution Z A n K) (zl : Labelled R Z)
    (inv : Modules.Invertible M.ideal.asModule) (sub : M.ideal.support ⊆ Z)
    (ls : selected ℱ Finset.univ ⊆ Z)


variable (v₁ : Boundary (augmented M.ideal.support ℱ))
    (tr : AdaptedResolution (M.ideal.inclusionMap.val.base ⁻¹' selected ℱ Finset.univ)
      (C.pull M.ideal.inclusionMap) (factorial (n+1)) (M.ideal.inclusionMap.val.base ⁻¹' K))

include ur zl in
example : ContactLift R Z A n K := ur.contact_lift zl

include c v₁ tr in
example : AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K :=
  c.lift_adapted v₁ tr

include c v₁ tr in
example : AdaptedResolution (selected ℱ Finset.univ) A (n+1) K :=
  (c.lift_adapted v₁ tr).mono Subset.rfl subset_union_right

include c v₁ tr in
example : CleanNear c.manifold (selected ℱ Finset.univ) A (n+1) K :=
  (c.lift_adapted v₁ tr).labelled v₁.forget subset_union_right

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


open scoped Classical
variable [Fintype ι] (h : Boundary D) (b : Stage π Z)
    (p : CompatibleCenter D Z) (d : _root_.IsDiscrete Z)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]

open Monomial.Parameters Filter
open scoped Topology
variable (g : IsComplexManifold R) (d₀ : ModeledAt R x (n+1))
    {s : Fin (n+1) → LocalRing R x} (e : maximalIdeal (LocalRing R x) = Ideal.span (range s))

variable (a : AnalyticSubset R Z) (b₀ : LocalBasis D x k)
    (b₁ : CenterBasis D Z x m (n+1)) (c₀ : Axes D x)
    (c₁ : CenterAxes D Z x m (n+1))

include b₀ h in
example : Nonempty (Axes D x) := b₀.axes h.manifold h.analytic

include b₁ a h in
example : Nonempty (CenterAxes D Z x m (n+1)) := b₁.axes h.manifold h.analytic a

include c₀ in
example : Nonempty (LocalBasis D x c₀.dim) := c₀.basis

include c₁ in
example : Nonempty (CenterBasis D Z x m (n+1)) := c₁.basis

example : Boundary D ↔ IsComplexManifold R ∧ (∀ i, AnalyticSubset R (D i)) ∧
      ∀ x, ∃ d, Nonempty (LocalBasis D x d) := boundary_iff_basis D

include h a in
example : CompatibleCenter D Z ↔ ∀ x ∈ Z, ∃ m n, Nonempty (CenterBasis D Z x m (n+1)) :=
  compatible_iff_basis h a

end
end Example4

section Example5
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


open scoped Classical
variable [Fintype ι] (h : Boundary D) (b : Stage π Z)
    (p : CompatibleCenter D Z) (d : _root_.IsDiscrete Z)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]

open Monomial.Parameters Filter
open scoped Topology
variable (g : IsComplexManifold R) (d₀ : ModeledAt R x (n+1))
    {s : Fin (n+1) → LocalRing R x} (e : maximalIdeal (LocalRing R x) = Ideal.span (range s))

variable (a : AnalyticSubset R Z) (b₀ : LocalBasis D x k)
    (b₁ : CenterBasis D Z x m (n+1)) (c₀ : Axes D x)
    (c₁ : CenterAxes D Z x m (n+1))

open Resolution.Marked
variable {M : Marked.FiniteIdeal R} (w : SimpleEquation M)
   (u : Boundary (augmented M.ideal.support D)) (q : M.ideal.base) (i₀ : ι)


variable {V : Set M.ideal.object.space} (hv : AnalyticSubset M.ideal.object V)
    (c : CompatibleCenter (inverse M.ideal.inclusionMap D) V)
    (b₃ : CenterBasis (inverse M.ideal.inclusionMap D) V q m n)
    (b₄ : Stage π (M.ideal.inclusionMap.val.base '' V))

include u w b₃ in
example : Nonempty (CenterBasis (augmented M.ideal.support D)
    (M.ideal.inclusionMap.val.base '' V) q.val m (n+1)) := b₃.ambient u w q

include u w hv c in
example : CompatibleCenter (augmented M.ideal.support D) (M.ideal.inclusionMap.val.base '' V) :=
  u.lift_center w hv c

include u w hv in
example (e₀ : Respects M.ideal.object
    (M.ideal.inclusionMap.val.base ⁻¹' selected D Finset.univ) V) :
    Respects R (M.ideal.support ∪ selected D Finset.univ) (M.ideal.inclusionMap.val.base '' V) :=
  u.lift_respects w hv e₀

include u w hv c b₄ in
example : Boundary (after π (augmented M.ideal.support D) (M.ideal.inclusionMap.val.base '' V)) :=
  u.lift_after w hv c b₄

end
end Example5

section Example6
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


open scoped Classical
variable [Fintype ι] (h : Boundary D) (b : Stage π Z)
    (p : CompatibleCenter D Z) (d : _root_.IsDiscrete Z)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]

open Monomial.Parameters Filter
open scoped Topology
variable (g : IsComplexManifold R) (d₀ : ModeledAt R x (n+1))
    {s : Fin (n+1) → LocalRing R x} (e : maximalIdeal (LocalRing R x) = Ideal.span (range s))

variable (a : AnalyticSubset R Z) (b₀ : LocalBasis D x k)
    (b₁ : CenterBasis D Z x m (n+1)) (c₀ : Axes D x)
    (c₁ : CenterAxes D Z x m (n+1))

open Resolution.Marked
variable {M : Marked.FiniteIdeal R} (w : SimpleEquation M)
   (u : Boundary (augmented M.ideal.support D)) (q : M.ideal.base) (i₀ : ι)


variable (t₁ : AlongCenter M.ideal Z 1)
    (e₁ : Respects R (M.ideal.support ∪ selected D Finset.univ) Z)
    (c₂ : CompatibleCenter (augmented M.ideal.support D) Z)
    (z₂ : Labelled R W) (v₂ : Respects R W Z)

include u c₂ b in
example : Boundary (augmented (Modification.strict π Z M.ideal.support) (after π D Z)) :=
  u.augmented_next c₂ b

include u w b t₁ e₁ in
example : Boundary (augmented (M.up b t₁).ideal.support (after π D Z)) :=
  u.augmented_up w b t₁ e₁

include u w b t₁ in
example : (M.up b t₁).ideal.support ∪ selected (after π D Z) Finset.univ =
    π.val.base ⁻¹' (M.ideal.support ∪ selected D Finset.univ ∪ Z) :=
  u.augmented_preimage w b t₁

include u w in
example : Labelled M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' selected D Finset.univ) :=
  Labelled.on_hypersurface u w

include z₂ v₂ in
example : Respects S (j.val.base ⁻¹' W) (j.val.base ⁻¹' Z) := z₂.pull_center v₂ j

end
end Example6

section Example7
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


open scoped Classical
variable [Fintype ι] (h : Boundary D) (b : Stage π Z)
    (p : CompatibleCenter D Z) (d : _root_.IsDiscrete Z)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]

open Monomial.Parameters Filter
open scoped Topology
variable (g : IsComplexManifold R) (d₀ : ModeledAt R x (n+1))
    {s : Fin (n+1) → LocalRing R x} (e : maximalIdeal (LocalRing R x) = Ideal.span (range s))

include g d₀ e in
example : ∃ c : Center g.chart.atlas x n,
      ∀ (W : Set R.space) {k : ℕ} (l : Fin k → Fin (n+1)), AnalyticSubset R W →
        (vanishing R W).atPoint x = Ideal.span (range (s ∘ l)) →
        ∀ᶠ z in 𝓝 x, z ∈ W ↔ ∀ j, c.e z (l j) = 0 :=
  manifold_coordinates g d₀ s e

include g d₀ e in
example (l : Fin k → Fin (n+1)) (a : AnalyticSubset R Z)
    (u : (vanishing R Z).atPoint x = Ideal.span (range (s ∘ l))) :
    ∃ (U : Opens (H (n+1))) (i : model U ⟶ R) (o : U),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ o.val = 0 ∧ i.val.base o = x ∧
      ∀ᶠ q : U in 𝓝 o, i.val.base q ∈ Z ↔ ∀ j, q.val (l j) = 0 := by
  obtain ⟨U,i,o,v,f,r,c⟩ := local_chart g d₀ s e
  exact ⟨U,i,o,v,f,r,c Z l a u⟩

include g d₀ e in
example (i : Fin (n+1)) (a : AnalyticSubset R Z)
    (u : (vanishing R Z).atPoint x = Ideal.span {s i}) :
    ∃ c : Center g.chart.atlas x n, ∀ᶠ z in 𝓝 x, z ∈ Z ↔ c.e z i = 0 := by
  obtain ⟨c,b⟩ := manifold_coordinates g d₀ s e
  refine ⟨c,?_⟩
  have v := b Z (fun _ : Fin 1 => i) a (by simpa [Function.comp_def] using u)
  simpa using v

end
end Example7

section Example8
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


open scoped Classical
variable [Fintype ι] (h : Boundary D) (b : Stage π Z)
    (p : CompatibleCenter D Z) (d : _root_.IsDiscrete Z)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]

open Monomial.Parameters Filter
open scoped Topology
variable (g : IsComplexManifold R) (d₀ : ModeledAt R x (n+1))
    {s : Fin (n+1) → LocalRing R x} (e : maximalIdeal (LocalRing R x) = Ideal.span (range s))

variable (a : AnalyticSubset R Z) (b₀ : LocalBasis D x k)
    (b₁ : CenterBasis D Z x m (n+1)) (c₀ : Axes D x)
    (c₁ : CenterAxes D Z x m (n+1))

open Resolution.Marked
variable {M : Marked.FiniteIdeal R} (w : SimpleEquation M)
   (u : Boundary (augmented M.ideal.support D)) (q : M.ideal.base) (i₀ : ι)

include u in
example : Boundary D := u.forget

include u w i₀ in
example : SimpleEquation ((Labels.idealOf u (some i₀)).pull M.ideal.inclusionMap) :=
  u.slice_equation w i₀

include u w i₀ q in
example : (vanishing M.ideal.object (inverse M.ideal.inclusionMap D i₀)).atPoint q =
    Ideal.map (M.ideal.germRestrict q) ((vanishing R (D i₀)).atPoint q.val) :=
  u.slice_at w i₀ q

include u w in
example : Boundary (inverse M.ideal.inclusionMap D) := u.on_slice w

include u w in
example : Simple M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' selected D Finset.univ) :=
  u.slice_simple w

include u w in
example (hc : C.Nonempty) :
    Smooth M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' stratum D C) ∧
    PureCodim M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' stratum D C) C.card :=
  u.slice_strata w hc

end
end Example8
