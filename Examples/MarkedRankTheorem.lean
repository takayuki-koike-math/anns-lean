import ANNS.ChapterIII.MarkedRankTheorem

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

variable (fc : ∀ x ∈ locus A.ideal (n+1), FlagAt h A n x)
    (hlc : ∀ x, localDim R x ≤ ↑(1+Λ.length))
    (hc₁ : ∀ M ∈ Λ, M ≤ A.derived h n)
    (ft : FullTermination A n)

include h ft in
example : Smooth R (locus A.ideal n) := ft.start h

include ft in
example : FullRegular A n := ft.regular

include h ft hn hc in
example (d : Dense A.ideal.supportᶜ) : ∃ k, ClearsFull A n K k := ft.realize h hn d hc

include h in
example (u : ∀ x ∈ locus A.ideal n, FullAt A n x) : FullTermination A n :=
  FullTermination.of_local h u

example (e : M ≤ A.derived h n) : M ^ factorial (n+1) ≤ A.coefficient h n :=
  Marked.FiniteIdeal.last_power h e

include u₁ hl hlc hc₁ in
example : FullTermination A (n+1) := u₁.derivative_termination h hlc hl hc₁

include fc in
example : MaximalOrder A.ideal (n+1) ∧ FullTermination A (n+1) := local_flags h fc

include fc hc in
example : ∃ k, ClearsFull A (n+1) K k := full_flags h fc hc

include fc hc in
example : Drops A (n+1) K := by
  obtain ⟨_,u⟩ := full_flags h fc hc
  exact u.clears.drops h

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

include a₁ h in
example (e : M ^ (n+1) ≤ A) : Contact h A n M := a₁.contact_of_power h e

include a₁ h hn in
example : MaximalOrder (A.joint n M).ideal n := FiniteIdeal.joint_maximum A h hn a₁

include h hn in
example : locus (A.joint n M).ideal n = locus A.ideal n ∩ M.ideal.support :=
  A.joint_locus M h hn

include h a₁ hd₃ hc hn in
example : Drops (A.joint n M) n K := a₁.separate_three h hd₃ hc A hn

include h in
example (e : M ^ (n+1) ≤ A) :
    (M.pull π) ^ factorial (n+1) ≤ (A.coefficient h n).pull π :=
  Marked.FiniteIdeal.trace_contains h π e

include h hn in
example : locus (A.cuts n Λ).ideal n =
    locus A.ideal n ∩ {x | ∀ Y ∈ Λ, x ∈ Y.ideal.support} :=
  Marked.FiniteIdeal.cuts_locus h A hn Λ

include h hn u₁ hl hf hc in
example (v : ∀ Y ∈ Λ, Y ^ n ≤ A) : Drops A n K := by
  apply SmoothFlag.of_powers (d := 2) _ u₁ h hf hc hn hl v
  rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
  exact CleanMaximal.marks (δ := 2) clean_two

include h hn u₁ hl hf hc he in
example : Separates A n Λ K := u₁.separates h hf hc hn hl he A

include h a₁ hn hc in
example (b : SimpleEquation B) (c : SimpleEquation (B.pull M.ideal.inclusionMap))
    (t : ∀ x, localDim R x ≤ 4) : Separates A n [M,B] K :=
  separate_pair_four h a₁ b c t hc A hn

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

example : ∃ l : (extendIdeal j I).object ⟶ I.object,
    LocallyRingedSpace.IsOpenImmersion l.val ∧
    l ≫ I.inclusionMap = (extendIdeal j I).inclusionMap ≫ j := open_slice I j

example (f : r.Unrestricted) (e : r.Follow A n D)
    (w : Drops D n (π.val.base ⁻¹' K)) : Drops A n K :=
  Drops.prepend f e w

include c in
example (w : Drops (C.pull M.ideal.inclusionMap) (factorial (n+1))
    (M.ideal.inclusionMap.val.base ⁻¹' K)) : Drops A (n+1) K := c.drops w

include c hc in
example (f : ResolvesMarks d) (u : ∀ x, localDim R x ≤ ↑(d+1)) : Drops A (n+1) K :=
  c.induction_step f u hc

include c hd₃ hc in
example : Drops A (n+1) K := c.three hd₃ hc

example : ResolvesMarks 2 := CleanMaximal.marks (δ := 2) clean_two

include h in
example (v : localDim R x ≤ 3) (o : HasOrder (A.atPoint x) (n+1)) :
    Drops A (n+1) {x} := point_three h v o

include h in
example (v : localDim R x ≤ 3) (o : HasOrder (A.atPoint x) (n+1)) :
    ∃ U : Opens R.space, x ∈ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Marked.Route π k)
        (D : Marked.FiniteIdeal T),
        r.Unrestricted ∧ r.Follow (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n :=
  lower_three h v o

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

variable (hi : I.IsCoherent) (cur : CurvilinearOver I K)
    (low : ∀ x ∈ K ∩ I.support, 2 ≤ localDim R x)

example {p : I.base} (v : EmbeddingAtMost I.object p m) :
    ∃ t : Fin m → LocalRing R p.val, maximalIdeal (LocalRing R p.val) =
      Ideal.span (range t) ⊔ I.atPoint p.val := v.lifts

include h in
example {p : I.base} (v : EmbeddingAtMost I.object p m) (hd : ↑(m+d) ≤ localDim R p.val) :
    LinearRankAtLeast (I.atPoint p.val) d := v.linear_rank h hd

include h cur low in
example (hx : x ∈ K ∩ I.support) : LinearTest I x := cur.test h low hx

include h hc hi cur low in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := curvilinear_2_71 h hi hc cur low

include h hc in
example (w : CurvilinearOver (A.derived h n).ideal K)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), 2 ≤ localDim R x) :
    CleanNear h ∅ A (n+1) K :=
  clean_curvilinear h hc w hd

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

include h hc hq in
example (v : Disjoint K Q) (a : Drops A n K) (b : Drops A n Q) : Drops A n (K ∪ Q) :=
  Drops.union h hc hq v a b

include h hc hq in
example (v : Disjoint (K ∩ Q) (locus A.ideal n))
    (a : Drops A n K) (b : Drops A n Q) : Drops A n (K ∪ Q) :=
  Drops.union_of_inter h a b hc hq v

include h in
example (w : (K ∩ locus A.ideal n).Finite) :
    Drops A n K ↔ ∀ x ∈ K ∩ locus A.ideal n, Drops A n {x} := Drops.finite_iff h w

include h in
example (a : Drops A n K) (v : locus A.ideal n ⊆ K) :
    ∃ k, Clears A n univ k := a.global h v

include h vf in
example : (∃ k, Clears A (n+1) univ k) ↔
    ∀ x ∈ locus A.ideal (n+1), Drops A (n+1) {x} := Clears.local_iff h vf

include h wf hd₃ in
example (w : (K ∩ locus A.ideal (n+1)).Finite) : Drops A (n+1) K :=
  finite_three h w (fun x _ => hd₃ x) (fun x _ => wf x)

include h wf hd₃ hc in
example (w : ∀ x ∈ K ∩ locus A.ideal (n+1), locus A.ideal (n+1) =ᶠ[𝓝 x] ({x} : Set R.space)) :
    Drops A (n+1) K := wf.discrete_three h (fun x _ => hd₃ x) hc w

include h wf vf hdf in
example :
    ∃ (k : ℕ) (T : LocRingSpC) (π : T ⟶ R) (r : Marked.Route π k) (D : Marked.FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n :=
  wf.finite_three h vf hdf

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

include h hs in
example (p : t'.Unrestricted) (f : t'.Follow (A.pull j) n H) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (a : Square j q' π) (r : Marked.Route π k)
        (D : Marked.FiniteIdeal T),
      Marked.Route.Extension h a t' r ∧ r.Follow A n D ∧ H = D.pull a.lift ∧
        locus D.ideal n ⊆ range a.lift.val.base := Marked.Route.extend h hs p f

include h hs in
example : Clears (A.pull j) n (j.val.base ⁻¹' K) k ↔ Clears A n K k :=
  Clears.extend_iff j h hs

include h hs in
example (v : Clears (A.pull j) n (j.val.base ⁻¹' K) k) : Clears A n K k :=
  v.extend j h hs

include h in
example (v : Clears A n (K ∩ locus A.ideal n) k) : Clears A n K k := v.of_inter h

include h in
example : Drops A n (K ∩ locus A.ideal n) ↔ Drops A n K := Drops.inter_iff h

include h in
example (e : Disjoint K (locus A.ideal n)) : Drops A n K := Drops.off h e

example (v : Drops A n K) (e : Z ⊆ K) : Drops A n Z := v.mono e

example (f : r.Follow A n D) (i₀ : L ⟶ T)
    (w : Disjoint (range i₀.val.base) (r.exceptionalProduct h).ideal.support) :
    D.pull i₀ = A.pull (i₀ ≫ π) := f.pull_away h i₀ w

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


open Marked.Labels
variable {l : List ι} {c₀ : Finset ι} (hc₀ : c₀.Nonempty) (hf₀ : ∀ x, localDim R x ≤ ↑(2+c₀.card))

example (i : ι) : SimpleEquation (idealOf v i) := Labels.simple v i

include v in
example (hx : x ∈ stratum ℱ c₀) :
    (vanishing R (stratum ℱ c₀)).atPoint x =
      ⨆ i : c₀, (vanishing R (ℱ i.val)).atPoint x := stratum_ideal v hx

example : meetSet (l.map (idealOf v)) = stratum ℱ l.toFinset := Labels.support_list v l

example (hl₀ : l.Nodup) (e : l ≠ []) :
    RegularIntersection (l.map (idealOf v)) := Labels.regular v hl₀ e

example (hl₀ : l.Nodup) :
    SmoothFlag (l.map (idealOf v)) := Labels.flag v hl₀

example : SmoothFlag (c₀.toList.map (idealOf v)) := Labels.flags v c₀

include hn hc₀ hf₀ hc in
example : Separates A n (c₀.toList.map (idealOf v)) K := Labels.marked v A hc₀ hf₀ hc hn

example (v : Boundary ℱ) (A : Marked.FiniteIdeal R) (hc : c₀.Nonempty)
    (hd : ∀ x, localDim R x ≤ ↑(2+c₀.card)) (u₀ : IsCompact K) (hn : 0 < n) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Marked.Route π k) (D : Marked.FiniteIdeal T),
        let i := inclusion R U
        let W := i.val.base ⁻¹' (locus A.ideal n ∩ stratum ℱ c₀)
        r.Unrestricted ∧ r.Follow (A.pull i) n D ∧ IsComplexManifold T ∧ Steps π W k ∧
          Over π W ∧ (∀ l ∈ c₀, ∃ N, r.Follow ((idealOf v l).pull i) 1 N ∧
            SimpleEquation N ∧ r.strictImage (i.val.base ⁻¹' ℱ l) = N.ideal.support) ∧
          Disjoint (locus D.ideal n)
            (stratum (fun l => r.strictImage (i.val.base ⁻¹' ℱ l)) c₀) := Labels.separate v A hc hd u₀ hn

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

include h a₁ in
example : PointTail M 1 := a₁.point_tail h

include a₂ hd₂ in
example : PointTail A (n+1) := a₂.point_tail hd₂

include aa in
example : PointTail (A.pull j) n := aa.pull j

include aa in
example (f : r.FullCentres A n D) (p : 0 < k) : _root_.IsDiscrete (locus D.ideal n) :=
  aa.discrete f p

include red in
example : RegularMark A n ∧ PointTail A n := red.result

include red in
example : ContactReduction (A.pull j) n := red.pull j

include v₀ in
example : PointTail A (n+1) := rank_point_tail h v₀

include v₀ in
example (f : r.FullCentres A (n+1) D) (p : 0 < k) :
    _root_.IsDiscrete (locus D.ideal (n+1)) := (rank_point_tail h v₀).discrete f p

include u in
example : ∃ U : Opens R.space, K ⊆ U ∧
      RegularMark (A.pull (inclusion R U)) (n+1) ∧ PointTail (A.pull (inclusion R U)) (n+1) :=
  rank_point_tail_near h u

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

include y₀ in
example (e : localDim R x ≤ ↑(d+2)) (w : (A.derived h n).rankAtLeast x (d+1)) :
    x ∈ regularRegion A (n+1) := regular_rank h y₀ e w

example : IsOpen (regularRegion A n) := regularRegion_open _ _

include h hn in
example : regularRegion (A.pull j) n = j.val.base ⁻¹' regularRegion A n :=
  regularRegion_pull j h hn

include v₀ in
example : RegularMark A (n+1) := regular_test h v₀

include v₀ hc in
example : ∃ k, ClearsFull A (n+1) K k := (regular_test h v₀).full h hc

include u in
example : ∃ U : Opens R.space, K ⊆ U ∧ RegularMark (A.pull (inclusion R U)) (n+1) :=
  rank_near h u

include u hc in
example : Drops A (n+1) K := rank_drop h u hc

include u hc in
example :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Marked.Route π k) (D : Marked.FiniteIdeal T),
        r.Unrestricted ∧ r.FullCentres (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n := rank_lower h u hc

include hd₃ hc in
example (w : ∀ x ∈ K ∩ locus A.ideal (n+1),
      ∃ a ∈ (A.derived h n).atPoint x, a ∉ maximalIdeal (LocalRing R x) ^ 2 ∧
      ∃ b ∈ (A.derived h n).atPoint x, b ∉ maximalIdeal (LocalRing R x) ^ 2 ⊔ Ideal.span {a}) :
    Drops A (n+1) K := rank_three h (fun x _ => hd₃ x) w hc

end
end Example8

section Example9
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

variable (hi : I.IsCoherent) (wI : ∀ x ∈ K ∩ I.support, LinearTest I x)

include h hc u in
example : CleanNear h ∅ A (n+1) K := clean_rank h u hc

include h hc hi wI in
example : ∃ U : Opens R.space, K ⊆ U ∧
    ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      LogResolution (Resolution.restrict I U) π := linear_log h hi.1 hc wI

include h hc hi wI in
example :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  rank_2_71 h hi hc wI

include h hc hi in
example (hd : ∀ x ∈ K ∩ I.support, localDim R x ≤ 3)
    (w : ∀ x ∈ K ∩ I.support,
      ∃ u ∈ I.atPoint x, u ∉ maximalIdeal (LocalRing R x) ^ 2 ∧
      ∃ v ∈ I.atPoint x, v ∉ maximalIdeal (LocalRing R x) ^ 2 ⊔ Ideal.span {u}) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  two_germs_2_71 h hi hc hd w

include h in
example (t : CleanNear h ∅ A 1 K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict A.ideal U) π :=
  t.log

end
end Example9

section Example10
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

include h in
example (hc : C.Nonempty) : CompatibleCenter D (stratum D C) := h.stratum_center hc

include h b d in
example : CompatibleCenter D Z := h.discrete_center b.over.downstairs d

include h b in
example (e : Disjoint Z (selected D Finset.univ)) : CompatibleCenter D Z :=
  h.disjoint_center b e

include h p b in
example : Boundary (after π D Z) := h.adapted p b

include h d b in
example : Boundary (after π D Z) := h.after_discrete d b

include h in
example : selected (after π D Z) Finset.univ =
    π.val.base ⁻¹' (selected D Finset.univ ∪ Z) := h.selected_after π Z

include h p b in
example : Simple T (π.val.base ⁻¹' (selected D Finset.univ ∪ Z)) :=
  h.simple_after p b

include h d b in
example : Simple T (π.val.base ⁻¹' (selected D Finset.univ ∪ Z)) :=
  h.simple_discrete d b

include p in
example : CompatibleCenter (inverse j D) (j.val.base ⁻¹' Z) := p.restrict j

end
end Example10

section Example11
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

variable [Fintype σ] {E : σ → Set R.space} (e : Boundary E)
    (u : selected E Finset.univ ⊆ selected D Finset.univ)
    (z : Normal R (W ∪ Z)) (s : Smooth R Z) (v : PureCodim R Z 1)

include h p in
example : Respects R (selected D Finset.univ) Z := h.respects p

include h p e u in
example : CompatibleCenter E Z := h.respects p e u

include h p e u b in
example : Boundary (after π E Z) := e.adapted (h.respects p e u) b

include h in
example (c : C.Nonempty) : Respects R (selected D Finset.univ) (stratum D C) :=
  h.respects_stratum c

include z s v in
example : Respects R W Z := Respects.divisor z s v

include b d in
example : Respects R W Z := Respects.discrete b.over.downstairs d

end
end Example11
