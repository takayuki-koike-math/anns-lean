import ANNS.ChapterIII.LocalResolutionDescent

section Proof0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open PointPrincipal PointBlowup IsLocalRing
variable {m n : ℕ} {x : R.space}
open TopologicalSpace Crossings
variable {Z K : Set R.space} {φ : T ⟶ R}

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hf : I.support.Finite) (a : ∀ x ∈ I.support, ∃ m : ℕ,
      I.atPoint x = maximalIdeal (LocalRing R x) ^ m) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support I.support.ncard ∧ LogResolution I π := by
  apply resolve_finite h hi hn hf
  intro y hy
  obtain ⟨l,hl⟩ := a y hy
  exact ⟨l,reduces_of_eq hl⟩

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (hr : ∀ x ∈ K ∩ I.support, (I.atPoint x).IsRadical) :
    ∃ U : Opens R.space, K ⊆ U ∧ Near I U := by
  obtain ⟨U,hu,T,π,a,_,_⟩ := isolated_reduced_2_71 h hi hn hc d hr
  exact ⟨U,hu,T,π,a⟩

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (d : IsolatedAlong I.support K) (a : ReductionsOn I (K ∩ I.support)) :
    ∃ U : Opens R.space, K ⊆ U ∧ LocalConstruction I U :=
  construction_along h hi hn hc d a

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (d : _root_.IsDiscrete I.support) (a : ReductionsOn I I.support) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (b : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil b.smooth D) :=
  discrete_2_71 h hi hn d a K hc

example (h : IsComplexSpace R) (hi : I.IsCoherent) (d : IsolatedAlong I.support K)
    (hx : x ∈ K ∩ I.support) :
    (I.atPoint x).radical = maximalIdeal (LocalRing R x) :=
  radical_eq_maximal h hi d hx

example (a : Over φ Z) (g : IsComplexManifold T) (hs : Disjoint W Z)
    (h : Simple R W) : Simple T (φ.val.base ⁻¹' W) :=
  simple_away a g hs h

example (a : Simple R W) (b : Simple R Z) (hs : Disjoint W Z) : Simple R (W ∪ Z) :=
  simple_disjoint a b hs

example (a : AlongSet I φ W n) (b : AlongSet (extendIdeal φ I) ρ (φ.val.base ⁻¹' Z) m)
    (hz : AnalyticSubset R Z) (hd : Dense (W ∪ Z)ᶜ) (hs : Disjoint W Z) :
    AlongSet I (ρ ≫ φ) (W ∪ Z) (n+m) :=
  a.comp b hz hd hs

end Proof0

section Proof1
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (W : Set R.space) :
    extendIdeal i (vanishing R W) = vanishing T (i.val.base ⁻¹' W) := vanishing_pull i W

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hw : AnalyticSubset R I.support) (hs : I.support ⊆ range i.val.base) :
    Modules.Invertible (extendIdeal i I).asModule ↔ Modules.Invertible I.asModule :=
  ⟨invertible_of_support i hw hs,invertible_pull i⟩

example [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : IdentityGluing.Square i ρ π) (a : Over π I.support) (hs : I.support ⊆ range i.val.base)
    (d : BlowsUp (extendIdeal i I) ρ) : BlowsUp I π := D.blowsUp a hs d

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (a : Over ρ (i.val.base ⁻¹' W))
    (d : BlowsUp (vanishing T (i.val.base ⁻¹' W)) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Over π W ∧
      BlowsUp (vanishing R W) π ∧ Nonempty (IdentityGluing.Square i ρ π) :=
  extend_universal i h hr hw hs a d

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) {Z : Set T.space} (hz : Z ⊆ i.val.base ⁻¹' W)
    (a : Over ρ Z) (s : Smooth T Z) (d : BlowsUp (vanishing T Z) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Stage π (i.val.base '' Z) ∧
      Nonempty (IdentityGluing.Square i ρ π) :=
  extend_center i h hr hw hs hz a s d

end Proof1

section Proof2
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) : IsComplexSpace T := space_out i h

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hw : AnalyticSubset R W) (h : W ⊆ range i.val.base)
    {Z : Set T.space} (hz : AnalyticSubset T Z) (hs : Z ⊆ i.val.base ⁻¹' W) :
    AnalyticSubset R (i.val.base '' Z) := analytic_image i hw h hz hs

example (D : IdentityGluing.Square i ρ π) (x : S.space) :
    π.val.base (D.lift.val.base x) = i.val.base (ρ.val.base x) := D.point x

example (D : IdentityGluing.Square i ρ π) (B : IdentityGluing.Square b (𝟙 L) π)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (hp : IsProperMap ρ.val.base) : IsProperMap π.val.base := D.proper B hc hp

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (a : Over ρ (i.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Over π W ∧ Nonempty (IdentityGluing.Square i ρ π) :=
  extend_modification i h hr hw hs a

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) {Z : Set T.space}
    (hz : Z ⊆ i.val.base ⁻¹' W) (a : Over ρ Z) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Over π (i.val.base '' Z) ∧
      Nonempty (IdentityGluing.Square i ρ π) := by
  apply extend_modification i h hr (analytic_image i hw hs a.analytic hz) (image_subset_range _ _)
  rwa [Set.preimage_image_eq _ (embedding i).injective]

end Proof2

section Proof3
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] {n : ℕ}
    (h : IsComplexManifold R) (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hs : I.support ⊆ range i.val.base) (a : Steps ρ (extendIdeal i I).support n)
    (k : IsComplexManifold S) (d : Principalized (extendIdeal i I) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π I.support n ∧
      LogResolution I π ∧ Nonempty (IdentityGluing.Square i ρ π) :=
  extend_principalization i h hw hd hs a k d

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hw : AnalyticSubset R W) (hs : W ⊆ range i.val.base)
    (a : Crossings.Simple T (i.val.base ⁻¹' W)) : Crossings.Simple R W := simple_in i h hw hs a

example {U : Opens R.space} (b : LocalConstruction I U) (h : IsComplexManifold R)
    (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hs : I.support ⊆ U) : LocalConstruction I ⊤ := b.enlarge h hw hd hs le_top

example (b : PrincipalizationInput) : PrincipalizationWithGluing := b.withGluing

example : PrincipalizationInput ↔ PrincipalizationWithGluing := principalization_iff_gluing

example (b : PrincipalizationInput) (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := b.compact_support h hi hn hc

example (d : DesingularizationInput) (b : PrincipalizationInput)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π :=
  b.resolve_singular d h hr hc

example (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    {f : T ⟶ R} (k : IsComplexManifold T) (t : Tower f (singular R))
    {U : Opens T.space} (hu : f.val.base ⁻¹' singular R ⊆ (U : Set T.space))
    (b : LocalConstruction (extendIdeal f (singularIdeal R)) U) :
    ∃ (S : LocRingSpC) (ψ : S ⟶ T),
      LogResolution (extendIdeal f (singularIdeal R)) ψ ∧
      LogResolution (singularIdeal R) (ψ ≫ f) :=
  resolve_singular_from_local h hr hc k t hu b

example (d : DesingularizationInput) (b : PrincipalizationInput)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧ Steps π (singular R) n ∧
      Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple T (π.val.base ⁻¹' singular R) :=
  b.remark_2_72_compact d h hr hc

end Proof3

section Proof4
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}

variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
open PointPrincipal
variable {K : Set R.space}
open IsLocalRing PointBlowup
variable {x : R.space}

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (f : ∀ x ∈ K ∩ I.support, InitialAt I x) :
    (K ∩ I.support).Finite ∧
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ I.support = K ∩ I.support ∧
      ∃ (T : LocRingSpC) (φ : T ⟶ R.restrict U) (m : ℕ),
        m ≤ (K ∩ I.support).ncard ∧ Steps φ (Resolution.restrict I U).support m ∧
          LogResolution (Resolution.restrict I U) φ :=
  initial_steps h hi hn hc (fun y hy => Or.inl (f y hy))

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (f : ∀ x ∈ K ∩ I.support, ∃ m : ℕ,
      I.atPoint x = maximalIdeal (LocalRing R x) ^ m) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil a.smooth D) := by
  apply initial_2_71 h hi hn hc
  intro y hy
  obtain ⟨k,hk⟩ := f y hy
  exact Or.inr ⟨k,reduces_of_eq hk⟩

example (hx : x ∈ I.support) (a : InitialAt I x) :
    ∃ U, IsOpen U ∧ U ∩ I.support = {x} :=
  a.isolated hx

example (h : IsComplexSpace R) (hx : x ∈ I.support)
    (a : ReducesPower (I.atPoint x) m) :
    ∃ U, IsOpen U ∧ U ∩ I.support = {x} :=
  reduction_isolated h hx a

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact I.support)
    (f : ∀ x ∈ I.support, InitialAt I x ∨ ∃ m, ReducesPower (I.atPoint x) m) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R) (m : ℕ), m ≤ I.support.ncard ∧
      Steps φ I.support m ∧ LogResolution I φ :=
  compact_support_steps h hi hn hc f

example (a : Base I) (hf : I.support.Finite) (l : R.space → ℕ)
    (f : ∀ x ∈ I.support, BoundAt I x (l x)) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R) (n : ℕ), n ≤ ∑ x ∈ hf.toFinset, l x ∧
      Steps φ I.support n ∧ LogResolution I φ :=
  bounded_finite a hf l f

end Proof4

section Proof5
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] {n : ℕ}
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (a : Steps ρ (singular T) n) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      Steps π (singular R) n ∧ IsComplexManifold G ∧ Over π (singular R) ∧
        IsoOver π (smoothOpen R) ∧ Nonempty (IdentityGluing.Square i ρ π) :=
  extend_singular_steps i h hr hs a k

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    extendIdeal i (singularIdeal R) = singularIdeal T := singular_ideal_pull i

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (a : LogResolution (singularIdeal T) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      LogResolution (singularIdeal R) π ∧ Nonempty (IdentityGluing.Square i ρ π) :=
  extend_singular_resolution i h hr hs a

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (hc : IsCompact (singular R)) (t : Tower ρ (singular T)) (k : IsComplexManifold S)
    {V : Opens S.space} (hv : ρ.val.base ⁻¹' singular T ⊆ (V : Set S.space))
    (b : LocalConstruction (extendIdeal ρ (singularIdeal T)) V) :
    ∃ (L : LocRingSpC) (ψ : L ⟶ S) (G : LocRingSpC) (π : G ⟶ R),
      LogResolution (extendIdeal ρ (singularIdeal T)) ψ ∧
      LogResolution (singularIdeal T) (ψ ≫ ρ) ∧ LogResolution (singularIdeal R) π ∧
      Nonempty (IdentityGluing.Square i (ψ ≫ ρ) π) :=
  from_two_neighborhoods i h hr hs hc t k hv b

example (p : PrincipalizationInput) {U : Opens R.space}
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    (hu : singular R ⊆ U) {f : S ⟶ R.restrict U}
    (t : Tower f (singular (R.restrict U))) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (n : ℕ), IsComplexManifold G ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple G (π.val.base ⁻¹' singular R) :=
  remark_2_72_neighborhood p h hr hc hu t k

end Proof5

section Proof6
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}

variable (a : T ⟶ R) (b : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion a.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range a.val.base ∨ x ∈ range b.val.base)

include hc in
example (f : T ⟶ L) (g : S ⟶ L)
    (he : ∀ {C : LocRingSpC} (i : C ⟶ T) (j : C ⟶ S),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      i ≫ a = j ≫ b → i ≫ f = j ≫ g) :
    ∃! u : R ⟶ L, a ≫ u = f ∧ b ≫ u = g := glue a b hc f g he

include hc in
example (u v : R ⟶ L) (h₁ : a ≫ u = a ≫ v) (h₂ : b ≫ u = b ≫ v) : u = v :=
  hom_ext a b hc h₁ h₂

example (i : C ⟶ T) (j : C ⟶ S) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] (e : i ≫ a = j ≫ b) :
    Nonempty (Union i j) := union_exists i j a b e

example (u : R ⟶ L) [LocallyRingedSpace.IsOpenImmersion (a ≫ u).val]
    [LocallyRingedSpace.IsOpenImmersion (b ≫ u).val]
    (cov : ∀ x : R.space, x ∈ range a.val.base ∨ x ∈ range b.val.base)
    (inj : Function.Injective u.val.base) : LocallyRingedSpace.IsOpenImmersion u.val :=
  cover_immersion a b u cov inj

end Proof6

section Proof7
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open PointPrincipal PointBlowup IsLocalRing
variable {m n : ℕ} {x : R.space}

example (g : IsComplexManifold R) (h : g.chart.dimension x = n+1)
    (hi : I.atPoint x = maximalIdeal (LocalRing R x) ^ m) (hs : I.support = {x})
    (hc : I.IsCoherent) : LogResolution I (blowdown g h) :=
  resolve_one g h (reduces_of_eq hi) hs hc

example (g : IsComplexManifold R) (h : g.chart.dimension x = n+1)
    (hi : I.atPoint x ≤ maximalIdeal (LocalRing R x) ^ m) (r : ℕ)
    (he : maximalIdeal (LocalRing R x) ^ (m+r) ≤ I.atPoint x * maximalIdeal (LocalRing R x) ^ r)
    (hs : I.support = {x}) (hc : I.IsCoherent) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support 1 ∧ LogResolution I π :=
  ⟨_,_,Steps.point g h (hs.ge (mem_singleton x)),resolve_one g h (m := m) ⟨hi,r,he⟩ hs hc⟩

example (g : IsComplexManifold R) (h : g.chart.dimension x = n+1)
    (hi : ReducesPower (I.atPoint x) m) (z : (blowup g h).space)
    (hz : (blowdown g h).val.base z = x) :
    (extendIdeal (blowdown g h) I).atPoint z =
      (vanishing (blowup g h) ((blowdown g h).val.base ⁻¹' {x})).atPoint z ^ m :=
  blowdown_of_reduction g h hi z hz

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {M : Atlas X} {p : X} (c : Center M p n) {J : DefiningIdeal M.object}

example (hc : J.IsCoherent) (hs : J.support = {p}) (a : FullInitial c J m) :
    LogResolution J c.morphism :=
  PointPrincipal.resolve c a hs hc

example (hc : J.IsCoherent) (hs : J.support = {p})
    (ha : J.atPoint p ≤ maximalIdeal (LocalRing M.object p) ^ m)
    (hb : ∀ j, coordinate c j ^ m ∈ J.atPoint p) :
    LogResolution J c.morphism :=
  PointPrincipal.resolve c (full_of_powers c ha hb) hs hc

example (a : FullInitial c J m) (y : c.space) (hy : y ∈ c.divisor) :
    (extendIdeal c.morphism J).atPoint y =
      (vanishing c.atlas.object c.divisor).atPoint y ^ m :=
  exceptional_stalk c a y hy

end Proof7

section Proof8
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open PointBlowup PointChart
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {A : Atlas X} {B : Atlas Y} {p : X}

example (i : A.object ⟶ B.object) [LocallyRingedSpace.IsOpenImmersion i.val] (p : X) :
    ∃ F : ChartMap A B, ∀ x : X, F.e x = i.val.base x := ChartMap.exists_of_open i p

example (F : ChartMap A B) (ℓ : Direction n) :
    F.send (p := p) (.above ℓ) = .above ℓ := rfl

example [T1Space X] [T1Space Y] (F : ChartMap A B) (c : Center A p n) :
    (F.pushCenter c).e.target = c.e.target := F.center_target c

example [T1Space X] [T1Space Y] (F : ChartMap A B) (c : Center A p n) :
    c.atlas.Regular (F.pushCenter c).atlas (F.up c) := F.up_regular c

example [T1Space X] [T1Space Y] (F : ChartMap A B) (c : Center A p n)
    (z : c.space) :
    (F.pushCenter c).atlas.RegularAt c.atlas (F.down c) (F.up c z) := F.down_regular c z

example [T2Space X] (c : Center A p n)
    (i : A.object ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hp : i.val.base p ∈ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W 1 ∧
      Nonempty (IdentityGluing.Square i c.morphism π) := extend_chart c i h hp

example (k : IsComplexManifold T) {x : T.space} (hp : k.chart.dimension x = n+1)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hx : i.val.base x ∈ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W 1 ∧
      Nonempty (IdentityGluing.Square i (blowdown k hp) π) := extend_point k hp i h hx

end Proof8

section Proof9
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
noncomputable section
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

example (D E : IdentityGluing.Extension i ρ W) :
    ∃ e : D.total ≅ E.total, e.hom ≫ E.proj = D.proj ∧ D.patch.lift ≫ e.hom = E.patch.lift :=
  ⟨D.compare E,D.compare_proj E,D.compare_patch E⟩

example {A : Set T.space} (a : Stage ρ A)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (ho : SmoothOff R W) (ha : A ⊆ i.val.base ⁻¹' W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Stage π (i.val.base '' A) ∧
      Nonempty (IdentityGluing.Square i ρ π) := extend_single a i h hr hw hs ho ha

example [LocallyRingedSpace.IsOpenImmersion i.val] (H : Ambient i W)
    (t : Tower ρ (i.val.base ⁻¹' W)) :
    Tower (H.limitSpace t).proj W := H.tower t

example [LocallyRingedSpace.IsOpenImmersion i.val] (H : Ambient i W)
    (t : Tower ρ (i.val.base ⁻¹' W)) (n : ℕ) :
    IdentityGluing.Square (H.initial_square t n).lift (t.edge n) ((H.tower t).edge n) :=
  H.edge_square t n

example [LocallyRingedSpace.IsOpenImmersion i.val] (H : Ambient i W)
    (t : Tower ρ (i.val.base ⁻¹' W)) (n : ℕ) :
    IdentityGluing.Square (H.initial_square t n).lift (t.tail n) ((H.tower t).tail n) :=
  H.tail_square t n

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (k : IsComplexManifold S) (t : Tower ρ (singular T))
    (a : Crossings.Simple S (ρ.val.base ⁻¹' singular T)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (g : Tower π (singular R)),
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple G (π.val.base ⁻¹' singular R) ∧ Nonempty (TowerSquare i t g) :=
  extend_snc_tower i h hr hs k t a

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (k : IsComplexManifold S) (t : Tower ρ (singular T)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), IsComplexManifold G ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ ∃ g : Tower π (singular R), ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (g.edge n) (preOpen (g.initial n) U)}.Finite := by
  obtain ⟨G,π,g,hg,m,e,_⟩ := extend_singular_tower i h hr hs k t
  exact ⟨G,π,hg,m,e,g,fun _ hu => g.locally_finite hu⟩

end
end Proof9

section Proof10
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}
variable [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]
open OpenRestriction

example (D : Square i ρ π) (a : Over π W) : Over ρ (i.val.base ⁻¹' W) :=
  modification D a

example (D : Square i ρ π) (a : BlowsUp I π) : BlowsUp (extendIdeal i I) ρ :=
  blows_up D a

example (a : Stage π W) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), (Over ρ ∅ ∨ Stage ρ (i.val.base ⁻¹' W)) ∧
      Nonempty (Square i ρ π) :=
  restrict_stage i a

example (D : Square i ρ π) (a : Over π W) (s : Steps π W n) :
    ∃ m ≤ n, Steps ρ (i.val.base ⁻¹' W) m :=
  steps_on_square D a s

example (a : Steps π W n) (k : IsComplexManifold G) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (m : ℕ), m ≤ n ∧
      Steps ρ (i.val.base ⁻¹' W) m ∧ IsComplexManifold S ∧ Nonempty (Square i ρ π) :=
  smooth_steps i a k

example (a : Simple R W) : Simple T (i.val.base ⁻¹' W) :=
  OpenRestriction.simple i a

example (D : Square i ρ π) (a : LogResolution I π) : LogResolution (extendIdeal i I) ρ :=
  log_on_square D a

example (a : LogResolution I π) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), LogResolution (extendIdeal i I) ρ :=
  (OpenRestriction.log i a).imp fun _ h => h.imp fun _ k => k.1

end Proof10

section Proof11
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}

variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
open PointPrincipal
variable {K : Set R.space}
open IdentityGluing.Prefix
variable {φ : T ⟶ R} {ψ : S ⟶ T}

example (s : Steps φ W n) : Nonempty (Tower φ W) := by
  obtain ⟨t,_⟩ := of_steps s
  exact ⟨t⟩

example (s : Steps φ W n) (t : Tower ψ (φ.val.base ⁻¹' W)) :
    ∃ u : Tower (ψ ≫ φ) W, Stationary t → Stationary u :=
  attach s t

example : (∃ n, Steps φ W n) ↔ ∃ t : Tower φ W, Stationary t :=
  finite_iff_stationary

example (h : IsComplexSpace R) (x : R.space) :
    TowerNear R x True ↔ NearPoint (singularIdeal R) x True False :=
  tower_iff_point h

example (h : IsComplexSpace R) (hr : Reduced R) (hf : (singular R).Finite) :
    (∃ (T : LocRingSpC) (φ : T ⟶ R) (t : Tower φ (singular R)),
      Stationary t ∧ IsComplexManifold T ∧
        (True → Simple T (φ.val.base ⁻¹' singular R))) ↔
      ∀ y ∈ singular R, TowerNear R y True :=
  tower_iff_finite h hr hf

example (h : IsComplexSpace R) (hr : Reduced R) (hf : (singular R).Finite)
    (f : ∀ y ∈ singular R, TowerNear R y True) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R), IsComplexManifold T ∧ Over φ (singular R) ∧
      IsoOver φ (smoothOpen R) ∧ Simple T (φ.val.base ⁻¹' singular R) ∧
      ∃ t : Tower φ (singular R), Stationary t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)}.Finite :=
  finite_tower_2_72 h hr hf f

end Proof11

section Proof12
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}
variable [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]
open OpenRestriction
open Levels Filter
noncomputable section

example (t : Tower π W) (D : Square i ρ π) : Tower ρ (i.val.base ⁻¹' W) :=
  Levels.pull t D

example (t : Tower π W) (D : Square i ρ π) :
    TowerSquare i (Levels.pull t D) t :=
  Levels.comparison t D

example (t : Tower π W) (D : Square i ρ π) {K : Set R.space}
    (hk : IsCompact K) (h : range i.val.base ∩ W ⊆ K) :
    ∃ m, Steps ρ (i.val.base ⁻¹' W) m :=
  finite_on t D hk h

example (t : Tower π W) (K : Set R.space) (hk : IsCompact K) :
    ∃ n, ∀ {T S : LocRingSpC} {j : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion j.val]
      {f : S ⟶ T}, Square j f π → range j.val.base ∩ W ⊆ K →
        ∃ m ≤ n, Steps f (j.val.base ⁻¹' W) m := by
  obtain ⟨n,h⟩ := (uniform_bound t K hk).exists
  exact ⟨n,fun D e => (h D e).2.2⟩

example (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexManifold G)
    (t : Tower π (singular R)) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (u : Tower ρ (singular T)),
      IsComplexManifold S ∧ Over ρ (singular T) ∧ IsoOver ρ (smoothOpen T) ∧
      Nonempty (TowerSquare i u t) :=
  singular_tower i h hr k t

example (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexManifold G)
    (t : Tower π (singular R)) (a : Simple G (π.val.base ⁻¹' singular R))
    (hc : IsCompact (closure (range i.val.base))) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (n : ℕ),
      IsComplexManifold S ∧ Steps ρ (singular T) n ∧ Over ρ (singular T) ∧
      IsoOver ρ (smoothOpen T) ∧ Simple S (ρ.val.base ⁻¹' singular T) ∧
      Nonempty (Square i ρ π) :=
  relatively_compact i h hr k t a hc

end
end Proof12

section Proof13
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}

variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (f : Family I F P r True True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support (∑ j ∈ F, r j) ∧ LogResolution I π :=
  f.log (Base.manifold h hi hn)

example (h : IsComplexSpace R) (hr : Reduced R)
    (f : Family (singularIdeal R) F P r True False) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧
      Steps π (singular R) (∑ j ∈ F, r j) ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) := by
  obtain ⟨T,π,k,t,a,b,s⟩ := f.desingularize h hr
  exact ⟨T,π,k,t,a,b,s trivial⟩

example (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) (a : ∀ x ∈ singular R, ResolvesAt R x False) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ),
      IsComplexManifold T ∧ Steps π (singular R) n ∧ Over π (singular R) := by
  obtain ⟨T,π,n,k,t,m,_,_⟩ := resolve_singular_finite h hr hf a
  exact ⟨T,π,n,k,t,m⟩

example (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) (a : ∀ x ∈ singular R, ResolvesAt R x True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple T (π.val.base ⁻¹' singular R) :=
  isolated_2_72 h hr hc a

example [LocallyRingedSpace.IsOpenImmersion i.val] {x : R.space}
    (e : range i.val.base ∩ singular R = {x}) (k : IsComplexManifold S)
    (t : Tower ρ (singular T)) (s : Simple S (ρ.val.base ⁻¹' singular T)) :
    ResolvesAt R x True := ResolvesAt.of_tower e k t (fun _ => s)

example (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite)
    (a : ∀ x ∈ singular R, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ range i.val.base ∩ singular R = {x} ∧
      ∃ (S : LocRingSpC) (ρ : S ⟶ T), LogResolution (singularIdeal T) ρ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π :=
  isolated_log h hr hf a

end Proof13

section Proof14
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}

variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
open PointPrincipal
variable {K : Set R.space}

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (d : IsolatedAlong I.support K) :
    (∃ U : Opens R.space, K ⊆ U ∧ Near I U) ↔
      ∀ x ∈ K ∩ I.support, ∃ (L : LocRingSpC) (b : L ⟶ R),
        LocallyRingedSpace.IsOpenImmersion b.val ∧ x ∈ range b.val.base ∧
          ∃ (S : LocRingSpC) (σ : S ⟶ L), LogResolution (extendIdeal b I) σ :=
  local_log_iff (Base.manifold h hi hn) hc d

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hf : I.support.Finite) (f : ∀ x ∈ I.support, NearPoint I x True True) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R), LogResolution I φ := by
  have a := Base.manifold h hi hn
  obtain ⟨_,k⟩ := (finite_iff a hf).mpr f
  obtain ⟨T,φ,_,b⟩ := Solved.log a k
  exact ⟨T,φ,b⟩

example (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) (f : ∀ x ∈ singular R, TowerNear R x True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple T (π.val.base ⁻¹' singular R) :=
  germ_2_72 h hr hf f

example (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact K) (d : IsolatedAlong (singular R) K)
    (f : ∀ x ∈ K ∩ singular R, TowerNear R x False) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (n : ℕ),
      IsComplexManifold T ∧ Steps π (singular (R.restrict U)) n ∧
        Over π (singular (R.restrict U)) := by
  obtain ⟨U,hu,_,T,π,l,k,t,m,_,_⟩ := singular_near_compact h hr hc d f
  exact ⟨U,hu,T,π,l,k,t,m⟩

example (h : IsComplexSpace R) (k : IsComplexManifold G)
    (t : Tower π (singular R)) (s : Simple G (π.val.base ⁻¹' singular R))
    (x : R.space) : NearPoint (singularIdeal R) x True False :=
  tower_near_point h k t (fun _ => s) x

end Proof14

section Proof15
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
set_option autoImplicit false
variable {C R T S L : LocRingSpC}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Modification ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
open Cartier Cartier.Pullback
variable {I : DefiningIdeal R}
open TopologicalSpace Reduction

open Separated Crossings
variable {Z : Set R.space} {N : LocRingSpC} {σ : N ⟶ L} {n m : ℕ}
variable [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]

example (u : Steps ρ (i.val.base ⁻¹' W) n) (k : IsComplexManifold S) :
    SmoothSplit ρ (i.val.base ⁻¹' W) n := split_steps u k

example (a : PairBase R W Z) (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (i.val.base ⁻¹' W) n) (v : Steps σ (b.val.base ⁻¹' Z) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (W ∪ Z) (n+m) ∧
      IsComplexManifold G ∧ Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) :=
  pair_steps a f g u v k l

example (a : PairBase R W Z) (e : I.support = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : LogResolution (extendIdeal i I) ρ) (v : LogResolution (extendIdeal b I) σ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution I π ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) :=
  pair_resolution a e f g u v

example (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (singular T) n) (v : Steps σ (singular L) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (singular R) (n+m) ∧
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) :=
  singular_steps h hr hw hz e f g u v k l

example (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : Steps ρ (singular T) n) (v : Steps σ (singular L) m)
    (k : IsComplexManifold S) (l : IsComplexManifold N)
    (c : Simple S (ρ.val.base ⁻¹' singular T)) (d : Simple N (σ.val.base ⁻¹' singular L)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), IsComplexManifold G ∧ Steps π (singular R) (n+m) ∧
      Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧ Simple G (π.val.base ⁻¹' singular R) := by
  obtain ⟨G,π,t,hG,y,j,s,_,_⟩ := singular_normal h hr hw hz e f g u v k l c d
  exact ⟨G,π,hG,t,y,j,s⟩

example (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z) (e : singular R = W ∪ Z)
    (f : Side i W Z) (g : Side b Z W)
    (u : LogResolution (singularIdeal T) ρ) (v : LogResolution (singularIdeal L) σ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution (singularIdeal R) π ∧
      Nonempty (Square i ρ π) ∧ Nonempty (Square b σ π) :=
  singular_log h hr hw hz e f g u v

end Proof15
