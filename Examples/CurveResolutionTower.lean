import ANNS.ChapterIII.CurveResolutionTower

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

open CurveBlowup Dimension Reduction
open Atlas.Ramification (FiniteMap)
variable {N : LocRingSpC} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}

example (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ singular R) :
    ¬ (maximalIdeal (LocalRing R x)).IsPrincipal :=
  nonprincipal h hr hx

example (k : IsComplexSpace T) (hr : Reduced T) (hy : y ∈ singular T)
    (hq : FiniteMap q) (hs : Function.Surjective q.val.base)
    (d : BlowsUp (vanishing T {y}) q) : ¬ FullAt q y :=
  not_full k hr hy hq hs d

example (h : IsComplexSpace R) (k : IsComplexSpace N) (hf : FiniteMap f) :
    WellFounded ((· > ·) : Bounds f x → Bounds f x → Prop) :=
  CurveBlowup.acc h k hf x

example (e : u ≫ π = f) (ev : v ≫ q = u) (e' : v ≫ q ≫ π = f)
    (b : Over q {y}) (d : BlowsUp (vanishing T {y}) q)
    (hq : FiniteMap q) (hv : FiniteMap v) (hs : Function.Surjective v.val.base)
    (hy : π.val.base y = x) (ht : y ∈ singular T) :
    level x e < level x e' :=
  level_lt e ev e' b d hq hv hs hy ht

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

open CurveBlowup Dimension Reduction
open Atlas.Ramification (FiniteMap)
variable {N : LocRingSpC} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}

open IdentityGluing Crossings TopologicalSpace
variable {A K : Set R.space}

example (a : Over f A) (hf : FiniteMap f) (hk : K.Finite) :
    ∃ P : Lifted f A, P.MaximalOn K := maximize a hf hk

example (a : Over f A) (h : IsComplexManifold N) (hd : ∀ p, localDim N p ≤ 1)
    (k : IsComplexSpace T) (e : u ≫ π = f) (hy : π.val.base y ∈ A)
    (d : BlowsUp (vanishing T {y}) q) : ∃! v : N ⟶ S, v ≫ q = u :=
  lifts a h hd k e hy d

example (h : IsComplexManifold R) (hd : ∀ p, localDim R p ≤ 1)
    (ha : AnalyticSubset R A) (hc : Dense Aᶜ) : Simple R A :=
  CurveBlowup.simple h hd ha hc

example (h : IsComplexSpace R) (hr : Reduced R) (hd : ∀ p, localDim R p ≤ 1)
    (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), Steps π (singular R) n ∧
      IsComplexManifold T ∧ Simple T (π.val.base ⁻¹' singular R) := by
  obtain ⟨T,π,n,s,k,_,_,b,_⟩ := compact_singular_2_72 h hr hd hc
  exact ⟨T,π,n,s,k,b⟩

example (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) [CompactSpace R.space] :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ),
      Steps π (singular R) n ∧ IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧ FiniteMap π ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {m : ℕ | ¬ IsoOver (t.edge m) (preOpen (t.initial m) U)}.Finite :=
  compact_2_72 h hr hd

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

open CurveBlowup Dimension Reduction
open Atlas.Ramification (FiniteMap)
variable {N : LocRingSpC} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}

open IdentityGluing Crossings TopologicalSpace
variable {A K : Set R.space}

open CurveBlowup.Exhaustion
open Normalization (ν space)

example (a : Over f (singular R)) (hf : FiniteMap f) (k : IsComplexManifold N)
    (hd : ∀ p, localDim R p ≤ 1) :
    ∃ t : Tower f (singular R), PointCenters t :=
  exists_tower a hf hd k

example (h : IsComplexSpace R) (hr : Reduced R) (hd : ∀ p, localDim R p ≤ 1) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) :=
  desingularization_input h hr hd

example (h : IsComplexSpace R) (hr : Reduced R) (hd : ∀ p, localDim R p ≤ 1) :
    IsComplexManifold (space h hr) ∧ Over (ν h hr) (singular R) ∧
      IsoOver (ν h hr) (smoothOpen R) ∧ Simple (space h hr) ((ν h hr).val.base ⁻¹' singular R) ∧
      ∃ t : Tower (ν h hr) (singular R), PointCenters t ∧
        (IsCompact (singular R) → Prefix.Stationary t ∧ ∃ m, Steps (ν h hr) (singular R) m) ∧
        ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)}.Finite :=
  normalization_tower h hr hd

example (h : IsComplexSpace R) (hr : Reduced R) (hd : ∀ p, localDim R p ≤ 1) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
      ∃ t : Tower π (singular R), PointCenters t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)}.Finite :=
  CurveBlowup.Exhaustion.remark_2_72 h hr hd

example (h : IsComplexSpace R) (hr : Reduced R) (hd : ∀ p, localDim R p ≤ 1)
    (hc : IsCompact (singular R)) :
    ∃ n, Steps (ν h hr) (singular R) n := by
  obtain ⟨_,_,_,_,_,_,hk,_⟩ := normalization_tower h hr hd
  exact (hk hc).2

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

open CurveBlowup Dimension Reduction
open Atlas.Ramification (FiniteMap)
variable {N : LocRingSpC} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}

open IdentityGluing Crossings TopologicalSpace
variable {A K : Set R.space}

open FiniteChange

example (a : Over π A) (U : Opens R.space)
    (hn : ∀ x ∈ U, Normalization.NormalPoint R x)
    (hf : ∀ x ∈ U, (π.val.base ⁻¹' {x}).Finite) :
    Normalization.IsomorphismOver π U := of_over a U hn hf

example (a : Over f A) (hf : FiniteMap f) (b : Over π A) (e : u ≫ π = f)
    (ha : SmoothOff R A) : Over u (singular T) :=
  tail_over a hf b e ha

example (a : Over f (singular R)) (hf : FiniteMap f) (h : IsComplexManifold N)
    (hd : ∀ p, localDim R p ≤ 1) (hs : (singular R).Finite) :
    ∃ n, Steps f (singular R) n := finite_steps a hf h hd hs

example (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) (hc : IsCompact (singular R)) :
    (∃ n, Steps (Normalization.ν h hr) (singular R) n) ∧
      ∃ t : Tower (Normalization.ν h hr) (singular R), Prefix.Stationary t :=
  normalization_steps h hr hd hc

end
end Example3

section Example4
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open TopologicalSpace ANNS.ChapterIII.ComplexTangent
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Descent LocalCoordinates

example {α : Type} (D : StrictBlowup.Descent.Family T R α) :
    ∃! f : T ⟶ R, ∀ j, D.i j ≫ f = D.v j := D.glue

example (a : Over π I.support) (f : S ⟶ R) (k : IsComplexSpace S)
    (hf : Modules.Invertible (extendIdeal f I).asModule)
    (hl : ∀ x, LocalLift π f x) : ∃! u : S ⟶ T, u ≫ π = f :=
  lift_global a f k hf hl

example (a : Over π I.support) (hi : Modules.Invertible (extendIdeal π I).asModule)
    (loc : ∀ {S : LocRingSpC} (f : S ⟶ R), IsComplexSpace S →
      Modules.Invertible (extendIdeal f I).asModule →
      ∀ x, f.val.base x ∈ I.support → LocalLift π f x) :
    BlowsUp I π := universal_at_center a hi loc

example {Ω : Opens (H n)} (h : IsComplexSpace R) (s : Fin n → Sections R.space ⊤)
    (hs : ∀ z, tuple (R := R) s z ∈ Ω) :
    ∃! f : R ⟶ model Ω, ∀ i, LocalCoordinates.pull f (coord Ω i) = s i :=
  exists_tuple h s hs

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

open TopologicalSpace ANNS.ChapterIII.ComplexTangent
open StrictBlowup.Coordinates

example {D : Opens (H (n+1))} (p : D) :
    BlowsUp (vanishing (model D) {p}) (centered p).morphism :=
  point_universal p

example (h : IsComplexSpace R) (hr : Reduced R) (hd : Dense ({x} : Set R.space)ᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Over π {x} ∧ BlowsUp (vanishing R {x}) π :=
  Coordinates.point h hr hd

example (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ Reduction.singular R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π (Reduction.singular R) 1 ∧ Over π {x} ∧ BlowsUp (vanishing R {x}) π :=
  singular_step h hr hx

example (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ Reduction.singular R)
    (f : S ⟶ R) (k : IsComplexSpace S)
    (hi : Modules.Invertible (extendIdeal f (vanishing R {x})).asModule) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π {x} ∧ ∃! u : S ⟶ T, u ≫ π = f := by
  obtain ⟨T,π,a,b⟩ := (Coordinates.singular h hr hx).stage
  exact ⟨T,π,a,b.universal f k hi⟩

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

open TopologicalSpace ANNS.ChapterIII.ComplexTangent
variable {c : S ⟶ R} {E : Set R.space}
example (a : Over π E) (d : BlowsUp (vanishing R E) π)
    (hc : ClosedEmbedding.Presentation c) (e : range c.val.base = W)
    (h : IsComplexSpace S) (hr : Reduced S) (hw : AnalyticSubset R W)
    (he : E ⊆ W) (hd : Dense (c.val.base ⁻¹' Eᶜ)) :
    let K := vanishing T (strict π E W)
    ∃ q : K.object ⟶ S, q ≫ c = K.inclusionMap ≫ π ∧ Over q (c.val.base ⁻¹' E) ∧
      BlowsUp (vanishing S (c.val.base ⁻¹' E)) q :=
  restrict_center a d hc e h hr hw he hd

example (a : HasPoint R x) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π {x} ∧ BlowsUp (vanishing R {x}) π := a.stage

example (a : ∀ (n : ℕ) (D : Opens (H (n+1))) (p : D), HasPoint (model D) p)
    (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ Reduction.singular R) :
    HasPoint R x := point_at_singular a h hr hx

example {i : T ⟶ R} (hf : ClosedEmbedding.Presentation i)
    (h : IsComplexSpace T) (hr : Reduced T) (hw : AnalyticSubset R (range i.val.base))
    (hd : Dense ({y} : Set T.space)ᶜ) (a : HasPoint R (i.val.base y)) :
    HasPoint T y := a.closed hf h hr hw hd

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

example (h : IsComplexSpace R) (hi : Modules.Invertible I.asModule) :
    Dense I.supportᶜ := StrictBlowup.dense h hi

example (h : IsComplexSpace R) (hr : Reduced R) (hf : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (hp : ∀ p : R.space, (I.atPoint p).IsPrincipal) :
    Modules.Invertible I.asModule := invertible_reduced h hr hf hd hp

example (a : Over π I.support) (b : S ⟶ R) (h : IsComplexSpace S)
    (hi : Modules.Invertible (extendIdeal b I).asModule)
    {u v : S ⟶ T} (hu : u ≫ π = b) (hv : v ≫ π = b) : u = v :=
  StrictBlowup.unique a b h hi hu hv

example (a : Over π I.support) (c : BlowsUp I π) (hw : AnalyticSubset R W)
    (b : S ⟶ R) (h : IsComplexSpace S)
    (hi : Modules.Invertible (extendIdeal b I).asModule)
    (he : (vanishing R W).Vanishes b) :
    ∃! u : S ⟶ (vanishing T (strict π I.support W)).object,
      u ≫ (vanishing T (strict π I.support W)).inclusionMap ≫ π = b :=
  strict_lift a hw b h hi he (c.universal b h hi).exists

example (a : BlowsUp I π) (h : Reduced R) (k : Reduced T)
    (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hp : IsProperMap π.val.base) : Over π I.support :=
  over_of_blowup a h k hw hd hp

end
end Example7
