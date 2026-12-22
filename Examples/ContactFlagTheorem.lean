import ANNS.ChapterIII.ContactFlagTheorem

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


variable (h₂ : ∀ x, localDim R x ≤ ↑(2+Λ.length)) (hi₆ : I.IsCoherent)
    (ct : ∀ M ∈ Λ, ContactCondition h A n M)
    (hc₆ : ∀ M ∈ Λ, ∀ x, M.atPoint x ≤ I.atPoint x)
    (vr : vanishing R I.support = I) (sf : I.support ⊆ meetSet Λ)
    {c₆ : Finset ι} (cf : c₆.Nonempty) (cs : I.support ⊆ stratum ℱ c₆)
    (hf₆ : ∀ x, localDim R x ≤ ↑(2+c₆.card))

include h ct h₂ u₁ hl hc in
example : AdaptedResolution ∅ A (n+1) K := u₁.adapted h h₂ hl ct hc

include h h₂ u₁ hl hc hn in
example : AdaptedResolution ∅ (A.cuts n Λ) n K := u₁.adapted_cuts h h₂ hl A hc hn

include h h₂ u₁ hl hc hi₆ hc₆ in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  flag_surface_2_71 h hi₆ u₁ hl h₂ hc₆ hc

include h h₂ u₁ hl he hc hi₆ vr sf in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  flag_reduced_2_71 h hi₆ u₁ hl h₂ he vr sf hc

include v hi₆ cf hf₆ vr cs hc in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  stratum_reduced_2_71 v hi₆ cf hf₆ vr cs hc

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


variable {Φ : MarkedCondition} (s₄ : Preserved Φ) (w₄ : SolvesWith Φ ↑(d+1) 0)
    (u₄ : AdaptedMaximal d) (p₄ : Φ R ∅ A n) (hd₄ : ∀ x, localDim R x ≤ ↑(d+1))
    (q₄ : BoundaryExtension R W k Z) (f₄ : Finset ι)

include v f₄ in
example : BoundaryExtension R ∅ f₄.card (selected ℱ f₄) :=
  BoundaryExtension.from_selection v f₄

include zl in
example : ∃ r, BoundaryExtension R ∅ r Z := BoundaryExtension.from_labelled zl

include s₄ w₄ u₄ in
example : SolvesWith Φ ↑(d+1) k := w₄.all s₄ u₄ k

include s₄ w₄ u₄ p₄ hd₄ hc hn zl in
example : AdaptedResolution Z A n K := w₄.labelled s₄ u₄ zl p₄ hd₄ hc hn

include s₄ w₄ u₄ p₄ hd₄ hc hn z in
example : AdaptedResolution Z A n K := w₄.simple s₄ u₄ z p₄ hd₄ hc hn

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


variable (c₅ : Contact h A n M) (z₅ : M ≤ A)
    (hi₅ : I.IsCoherent) (ei₅ : ∀ x, M.atPoint x ≤ I.atPoint x)

include c₅ z hd₃ hc in
example : AdaptedResolution Z A (n+1) K := c₅.boundary_three z hd₃ hc

include c₅ z hd₃ hc in
example : CleanNear h Z A (n+1) K := c₅.clean_three z hd₃ hc

include a₁ h z₅ z hd₃ hc in
example : AdaptedResolution Z A 1 K := a₁.subscheme_three h z₅ z hd₃ hc

include a₁ h z₅ z hd₃ hc in
example : ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
        LogResolution (Resolution.restrict A.ideal U) π ∧
        Simple T ((π ≫ inclusion R U).val.base ⁻¹' (Z ∪ A.ideal.support)) :=
  (a₁.clean_subscheme h z₅ z hd₃ hc).relative_log

include h hi₅ hd₃ hc a₁ ei₅ in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  hypersurface_2_71 h hi₅ hd₃ hc a₁ ei₅

include h hi₅ z hd₃ hc a₁ ei₅ in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
      Simple T ((π ≫ inclusion R U).val.base ⁻¹' (Z ∪ I.support)) ∧
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  hypersurface_relative_2_71 h hi₅ z hd₃ hc a₁ ei₅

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


variable (am : AdaptedMaximal d) (dim₁ : ∀ x, localDim R x ≤ ↑(d+1))
    (t₂ : Contact h A n M) (o₃ : SurfaceDescent.HasOrder (A.atPoint x) (n+1))

include c am v₁ dim₁ hc in
example : AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K :=
  c.adapted_step v₁ am dim₁ hc

include c v₁ hd₃ hc in
example : AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K :=
  c.adapted_three v₁ hd₃ hc

include t₂ hd₃ hc in
example : AdaptedResolution M.ideal.support A (n+1) K := t₂.adapted_three hd₃ hc

include h o₃ in
example (e₃ : localDim R x ≤ 3) : AdaptedResolution ∅ A (n+1) {x} :=
  adapted_point_three h e₃ o₃

include h o₃ in
example (e₃ : localDim R x ≤ 3) : CleanNear h ∅ A (n+1) {x} :=
  (adapted_point_three h e₃ o₃).clean h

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


variable (t₃ : TransverseLabel R M.ideal.support Z) (d₃ : SimpleEquation M)
    (m₃ : M.ideal.support ∩ locus A.ideal n = ∅) (i₃ : ι) {f₃ : Finset ι}

include t₃ in
example : Labelled R (M.ideal.support ∪ Z) := t₃.together

include v i₃ in
example (ha : i₃ ∉ f₃) : TransverseLabel R (ℱ i₃) (selected ℱ f₃) :=
  transverse_of_label v ha

include t₃ d₃ hd₃ hc hn in
example : AdaptedResolution (M.ideal.support ∪ Z) (A.joint n M) n K :=
  t₃.joint_three d₃ A hd₃ hc hn

include t₃ d₃ hd₃ hc hn in
example : CleanNear t₃.labelled.simple.1.1.1 (M.ideal.support ∪ Z) (A.joint n M) n K :=
  t₃.together.realize (t₃.joint_three d₃ A hd₃ hc hn)

include t₃ ur m₃ in
example : AdaptedResolution (M.ideal.support ∪ Z) A n K :=
  ur.away t₃.labelled t₃.closed (disjoint_iff_inter_eq_empty.mpr m₃).symm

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


variable (incl : Z ⊆ M.ideal.support) (ma : AlongCenter M.ideal Z 1) (hx : x ∈ Z)

include u in
example (q' : x ∈ M.ideal.support) :
    ∃ (s : LocalRing R x) (J : Ideal (LocalRing R x)),
      (vanishing R M.ideal.support).atPoint x = Ideal.span {s} ∧
      (∀ i : through D x, (vanishing R (D i.val)).atPoint x ≤ J) ∧
      s ∉ J ⊔ maximalIdeal (LocalRing R x) ^ 2 :=
  u.independent_equation q'

include u b₁ hx incl in
example : Nonempty (CenterBasis (augmented M.ideal.support D) Z x m (n+1)) :=
  b₁.add_hypersurface u hx incl

include u a incl p in
example : CompatibleCenter (augmented M.ideal.support D) Z := u.add_hypersurface a incl p

include u a incl p in
example : Respects R (M.ideal.support ∪ selected D Finset.univ) Z :=
  u.incident_respects a incl p

include u b incl p in
example : Boundary (augmented (Modification.strict π Z M.ideal.support) (after π D Z)) :=
  u.incident_next b incl p

include u w b ma p in
example : Boundary (augmented (M.up b ma).ideal.support (after π D Z)) :=
  u.incident_up w b ma p

end
end Example5
