import ANNS.ChapterIII.SurfaceResolution

section Example0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
open Crossings
variable {W E K : Set R.space}
example (h : IsComplexSpace R) (hw : AnalyticSubset R W) (he : AnalyticSubset R E) :
    IsolatedMeet R W E x ↔ PointAt (R := R) (W ∩ E) x := isolated_iff h hw he

example (a : SurfacePair R W E K) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), Steps π (W ∪ E) m ∧ IsComplexManifold T ∧
      ∀ z ∈ π.val.base ⁻¹' K, z ∈ π.val.base ⁻¹' (W ∪ E) →
        SimpleAt T (π.val.base ⁻¹' (W ∪ E)) z := a.resolve

example (hw : Codimension.Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
      Steps π W m ∧ Over π W ∧ Codimension.Hypersurface T (π.val.base ⁻¹' W) ∧
      ∀ z ∈ π.val.base ⁻¹' (K ∩ W), SimpleAt T (π.val.base ⁻¹' W) z :=
  resolve_total hw hk hd

example (hw : Codimension.Hypersurface R W) (hk : IsCompact W)
    (hd : ∀ z ∈ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
      Steps π W m ∧ Over π W ∧ Simple T (π.val.base ⁻¹' W) := resolve_total_compact hw hk hd

end
end Example0

section Example1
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
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
open SurfaceDescent IsLocalRing PointBlowup PointPrincipal
open scoped ENat
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {x : R.space}
open ANNS.ChapterIII.Coherence
variable {n : ℕ}
variable {K : Set R.space}
open Crossings

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : AnalyticSubset R W) (hx : x ∈ W) (ha : NormalAt R W x)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x) :
    SimpleAt (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) z :=
  above_normal h hp hw hx ha z hz

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : Simple R W) : Simple (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) :=
  blowdown_simple h hp hw

example {f : T ⟶ R} (a : PointSequence I f n) (hw : Simple R W) :
    Simple T (f.val.base ⁻¹' W) := a.simple hw

example {f : T ⟶ R} (a : Principalization I f n) (hw : Simple R I.support) :
    Principalized I f := ⟨a.invertible,a.seq.simple hw⟩

example {f : T ⟶ R} (a : Principalization I f n) (hw : Simple R I.support) :
    ∃! D : Cartier.Divisor T, DefinesIdeal (extendIdeal f I) D ∧
      HasSNC (toWeil a.seq.smooth D) :=
  (principalized_iff a.seq.smooth).mp ⟨a.invertible,a.seq.simple hw⟩

end Example1

section Example2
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
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
open SurfaceDescent IsLocalRing PointBlowup PointPrincipal
open scoped ENat
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {x : R.space}

example (c : Center M p 1) :
    maximalIdeal (LocalRing M.object p) = Ideal.span {coordinate c 0,coordinate c 1} :=
  coordinate_pair c 0

example [T1Space X] (c : Center M p 1) (z : c.space) (hz : z ∈ c.divisor) :
    HasChart (sharp c.morphism z) := has_chart c hz

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (y : (blowup h hp).space) (hy : (blowdown h hp).val.base y = x) :
    HasChart (sharp (blowdown h hp) y) := blowdown_chart h hp y hy

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hi : I.IsCoherent) {K : Set R.space} (hd : IsolatedAlong I.support K)
    (hx : x ∈ K ∩ I.support)
    (y : (blowup h hp).space) (hy : (blowdown h hp).val.base y = x) :
    ∃ m : ℕ, ∃ J : Ideal (LocalRing (blowup h hp) y),
        (extendIdeal (blowdown h hp) I).atPoint y =
          (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint y ^ m * J ∧
        maximalIdeal (LocalRing (blowup h hp) y) ≤ J.radical ∧
        Order.coheight J + 1 ≤ Order.coheight (I.atPoint x) ∧
        Order.coheight (I.atPoint x) < ⊤ := by
  have hr := radical_eq_maximal (example_2_31_i h) hi hd hx
  obtain ⟨m,_,_,a⟩ := blowdown_drop h hp (I := I) hx.2 hr.ge y hy
  exact ⟨m,a⟩

end Example2

section Example3
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent IsLocalRing
open scoped ENat
set_option autoImplicit false
variable {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    {Q : Ideal A} {J : Ideal B} {f : A →+* B} {x y : A} {s t : B} {m n : ℕ}

example (h : maximalIdeal A ≤ Q.radical) : Order.coheight Q < ⊤ := finite_colength h

example (h : Chart f x y s t) (ho : HasOrder Q m) :
    t ^ m ∈ weak f Q s m ⊔ Ideal.span {s} := h.along ho

example (h : Chart f x y s t) (ho : HasOrder Q m)
    (hq : maximalIdeal A ≤ Q.radical) : Lifts f (s ^ m) (weak f Q s m) :=
  h.weak_lifts ho hq

example (h : Chart f x y s t) (ho : HasOrder Q m) (hn : Q ≠ ⊤)
    (hq : maximalIdeal A ≤ Q.radical) (hb : Order.coheight Q ≤ (n : ℕ∞) + 1) :
    Order.coheight (weak f Q s m) ≤ (n : ℕ∞) :=
  h.next_bound ho hn hq hb

example (h : Chart f x y s t) (hn : Q ≠ ⊤) (hq : maximalIdeal A ≤ Q.radical) :
    ∃ J : Ideal B, (∃ m : ℕ, Ideal.map f Q = Ideal.span {s ^ m} * J) ∧
      maximalIdeal B ≤ J.radical ∧
      Module.length B (B ⧸ J) + 1 ≤ Module.length A (A ⧸ Q) ∧
      Module.length A (A ⧸ Q) < ⊤ := by
  obtain ⟨m,_,_,he,hj,hl⟩ := h.step hn hq
  exact ⟨_,⟨m,he⟩,hj,hl⟩

end Example3

section Example4
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {W E : Set R.space}
example {A : Type} [CommRing A] {J K : Ideal A} {a : A} (h : K ≤ J)
    (ha : a ∈ J) (hc : ∀ z ∈ J, ∃ c, z - a*c ∈ K) :
    Order.coheight K = Order.coheight (residual K a) + Order.coheight J :=
  split_length h ha hc

example (h : IsComplexSpace R) (hi : IsolatedMeet R W E x) :
    contactAt R W E x < ⊤ := contact_finite h hi

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : AnalyticSubset R W) (hx : x ∈ W)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)
    (hl : LinearAt R W x) :
    LinearAt (blowup h hp) (strict (blowdown h hp) {x} W) z :=
  LinearAt.above h hp hw hx z hz hl

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : AnalyticSubset R W) (hx : x ∈ W)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)
    (he : Codimension.Hypersurface R E) (hx' : x ∈ E)
    (hl : LinearAt R W x) (hi : IsolatedMeet R W E x)
    (ht : ¬ TransverseAt (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' E) z) :
    contactAt (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' E) z + 1 ≤ contactAt R W E x :=
  contact_above h hp hw hx z hz he hx' hl hi ht

end
end Example4

section Example5
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
example (h : IsComplexManifold R) (hd : ModeledAt R x 2) :
    HasFrame (constants R x) := frame h hd

example (h : IsComplexManifold R) (hd : ModeledAt R x 2) (a : LocalRing R x)
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical) :
    maximalIdeal (LocalRing R x) ≤ (tj R x a).radical := tj_isolated h hd hn hr

example {a : LocalRing R (π.val.base y)} {s w : LocalRing T y} {m : ℕ}
    (t : Transform π y a s w m) (ha : a ∉ maximalIdeal (LocalRing R (π.val.base y)) ^ 2) :
    maximalIdeal (LocalRing T y) ≤ Ideal.span {s,w} := (t.smooth ha).2

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)
    {a : LocalRing R ((blowdown h hp).val.base z)}
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical)
    (ha : a ∈ maximalIdeal (LocalRing R ((blowdown h hp).val.base z)) ^ 2)
    (hb : Order.coheight (tj R _ a) ≤ (n : ℕ∞) + 1) :
    ∃ s w m, Transform (blowdown h hp) z a s w m ∧
      Order.coheight (tj (blowup h hp) z w) ≤ (n : ℕ∞) := by
  obtain ⟨s,w,m,t,_⟩ := blowdown_transform h hp z hz hn hr
    (Ideal.pow_le_self (by decide : 2 ≠ 0) ha)
  exact ⟨s,w,m,t,t.next ha hb⟩

end
end Example5

section Example6
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
open Filter Reduction
open scoped Topology
variable {W K : Set R.space} {Z : Set T.space}
example (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ singular R)
    (hd : Dimension.localDim R x ≤ 1) :
    ∀ᶠ y in 𝓝 x, y ∈ singular R → y = x :=
  singular_isolated h hr hx hd

example (hw : Codimension.Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    {z ∈ K | ¬ LinearAt R W z}.Finite := finite_nonlinear hw hk hd

example (a : CurveSequence W π Z n) : Z ⊆ π.val.base ⁻¹' W ∧ Steps π W n :=
  ⟨a.subset,a.steps subset_rfl⟩

example (hw : Codimension.Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ), CurveSequence W π Z m ∧
      Over π W ∧ ∀ z ∈ π.val.base ⁻¹' K, LinearAt T Z z := by
  obtain ⟨T,π,Z,m,c,_,a,_,hz⟩ := linearize hw hk hd
  exact ⟨T,π,Z,m,c,a,hz⟩

end
end Example6

section Example7
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve IsLocalRing
open scoped ENat
noncomputable section
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a : A} {s t w : B} {m : ℕ}
example (hf : HasFrame α) (he : maximalIdeal A = Ideal.span {x,y}) :
    Nonempty (Partials α x y) := hf.pair he

variable [IsNoetherianRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [IsNoetherianRing B] [IsDomain B] [UniqueFactorizationMonoid B]
example (hf : HasFrame α) (hd : ringKrullDim A ≤ 2) (hn : a ≠ 0)
    (hr : (Ideal.span {a}).IsRadical) :
    Module.length A (A ⧸ jac α a) < ⊤ := jac_finite hf hd hn hr

example (h : Chart f x y s t) (hc : Coeff α) (hf : HasFrame α)
    (hβ : HasFrame β) (e : ∀ c, f (α c) = β c)
    (hm : Exact a (m+1)) (he : f a = s ^ (m+1) * w)
    (hi : maximalIdeal A ≤ (jac α a).radical) :
    ¬ s ∣ w ∧ (Ideal.span {w}).IsRadical :=
  ⟨strict_coprime h hβ hm he,transform_reduced h hc hf hβ e hm he hi⟩

example (h : Chart f x y s t) (hc : Coeff α) (hf : HasFrame α)
    (hβ : HasFrame β) (e : ∀ c, f (α c) = β c) (hd : ringKrullDim A ≤ 2)
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical) (ha : a ∈ maximalIdeal A ^ 2) :
    ∃ m w, f a = s ^ (m+1) * w ∧
      Module.length B (B ⧸ jac β w) + 1 ≤ Module.length A (A ⧸ jac α a) := by
  obtain ⟨m,w,_,he,_,_,_,_,hl,_⟩ := singular_step h hc hf hβ e hd hn hr ha
  exact ⟨m,w,he,hl⟩

end
end Example7

section Example8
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
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
open SurfaceDescent IsLocalRing PointBlowup PointPrincipal
open scoped ENat
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {x : R.space}
open ANNS.ChapterIII.Coherence
variable {n : ℕ}

example (h : IsComplexSpace R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact (bad I)) (hb : ∀ z ∈ bad I, ∃ m, Bound (I.atPoint z) m) :
    (bad I).Finite := by
  simpa only [inter_self] using bad_finite h hi hc (fun z hz => hb z hz.1)

example (h : Bound (I.atPoint x) 0) : (I.atPoint x).IsPrincipal := h.principal

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (a : Bound (I.atPoint x) (n+1))
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x) :
    Bound ((extendIdeal (blowdown h hp) I).atPoint z) n := Bound.at_center h hp a z hz

example (a : Controlled I (n+1)) (hx : x ∈ excess I n)
    (hp : a.smooth.chart.dimension x = 1+1) :
    Controlled (extendIdeal (blowdown a.smooth hp) I) (n+1) ∧
    (excess (extendIdeal (blowdown a.smooth hp) I) n).ncard < (excess I n).ncard :=
  ⟨a.transform hp,a.decrease hx hp⟩

end Example8

section Example9
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
open ANNS.ChapterIII.Coherence TopologicalSpace Crossings
variable {K : Set R.space} {I : DefiningIdeal R}

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (hd : ∀ z ∈ K ∩ I.support, ModeledAt R z 2) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil a.smooth D) :=
  surface_2_71 h hi hn hc hd

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact I.support) (hd : ∀ z : R.space, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π :=
  compact_surface h hi.1 (hn.dense h hi.1) hc (fun z _ => hd z)

example (a : LogResolution I π) :
    ∃ D : Cartier.Divisor T, DefinesIdeal (extendIdeal π I) D ∧
      Weil.support (toWeil a.smooth D) = π.val.base ⁻¹' I.support ∧
      ExceptionalLocus π ⊆ Weil.support (toWeil a.smooth D) ∧
      Simple T (Weil.support (toWeil a.smooth D) ∪ ExceptionalLocus π) := by
  obtain ⟨D,⟨d,_⟩,_⟩ := a.formula_168
  exact ⟨D,d,a.support d,a.exceptional d⟩

example (a : LogResolution I π) (hy : π.val.base y ∈ I.support) :
    Monomial (extendIdeal π I) y := a.monomial hy

end
end Example9

section Example10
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
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
open SurfaceDescent IsLocalRing PointBlowup PointPrincipal
open scoped ENat
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {x : R.space}
open ANNS.ChapterIII.Coherence
variable {n : ℕ}
variable {K : Set R.space}
open Crossings

example (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (hd : PureDim R 2)
    (ha : ∀ z ∈ K ∩ I.support, NormalAt R I.support z) :
    ∃ U : TopologicalSpace.Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π :=
  prepared_neighbourhood h hi hn hc (fun z hz => ⟨hd z,Or.inr (ha z hz)⟩)

example (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (hd : PureDim R 2)
    (ha : _root_.IsDiscrete I.support) :
    ∃ U : TopologicalSpace.Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
        (b : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil b.smooth D) :=
  isolated_2_71 h hi hn hc (fun z _ => hd z) (isolated_along ha K)

example (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact I.support) (hd : PureDim R 2)
    (ha : ∀ z ∈ I.support, PreparedAt R I.support z) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π :=
  compact_prepared h hi hn hc (fun z hz => ⟨hd z,ha z hz⟩)

example (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (hd : PureDim R 2)
    (ha : ∀ z ∈ K ∩ I.support, PointAt (R := R) I.support z ∨ NormalAt R I.support z) :
    ∃ U : TopologicalSpace.Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (b : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil b.smooth D) :=
  prepared_2_71 h hi hn hc (fun z hz => ⟨hd z,ha z hz⟩)

end Example10

section Example11
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
open Reduction Crossings
variable {W E K : Set R.space} (hw : Codimension.Hypersurface R W)

include hw in
example (hd : ModeledAt R x 2) (hx : x ∈ W) :
    LinearAt R W x ↔ SmoothLocus.At R W x 1 := linear_iff hw hd hx

include hw in
example (he : Codimension.Hypersurface R E) (hd : ModeledAt R x 2)
    (hx : x ∈ W ∩ E) (ht : maximalIdeal (LocalRing R x) ≤ meetIdeal R W E x) :
    SimpleAt R (W ∪ E) x := transverse hw.1 hd hw he hx ht

include hw in
example (hk : IsCompact K) (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ),
      CurveSequence W π Z m ∧ Steps π (singularPart R W) m ∧
      Over π (singularPart R W) ∧ ∀ z ∈ π.val.base ⁻¹' K ∩ Z, SmoothLocus.At T Z z 1 := by
  obtain ⟨T,π,Z,m,c,s,b,_,hz⟩ := resolve_curve hw hk hd
  exact ⟨T,π,Z,m,c,s,b,fun z h => (hz z h).1⟩

include hw in
example (hk : IsCompact (singularPart R W)) (hd : ∀ z ∈ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ),
      CurveSequence W π Z m ∧ Steps π (singularPart R W) m ∧
      Over π (singularPart R W) ∧ Simple T Z ∧ ∀ z ∈ Z, SmoothLocus.At T Z z 1 :=
  resolve_singular_compact hw hk hd

end
end Example11

section Example12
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
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
open SurfaceDescent IsLocalRing PointBlowup PointPrincipal
open scoped ENat
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {x : R.space}
open ANNS.ChapterIII.Coherence
variable {n : ℕ}
variable {K : Set R.space}

example {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A] (hd : ringKrullDim A ≤ 2)
    (Q : Ideal A) : ∃ m, Bound Q m := factorial_bound hd Q

example (a : Controlled I n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), PointSequence I π m := a.sequence

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hc : IsCompact (bad I))
    (hn : NonzeroOnComponents I) (hd : ∀ z, h.chart.dimension z = 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), Principalization I π m :=
  principalize h hi.1 (hn.dense h hi.1) hc (fun z _ => h.chart.dimension_iff.mp (hd z))

example (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) (hd : ∀ z ∈ K, h.chart.dimension z = 2) :
    ∃ U : TopologicalSpace.Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (m : ℕ), IsComplexManifold T ∧
        Steps π (Resolution.restrict I U).support m ∧ Over π (bad (Resolution.restrict I U)) ∧
        ∃! D : Cartier.Divisor T, ∃ hD : Effective D,
          extendIdeal π (Resolution.restrict I U) = Twist.ideal hD :=
  surface_168 h hi hn hc (fun z hz => h.chart.dimension_iff.mp (hd z hz.1))

example {π : T ⟶ R} (a : Principalization I π n) :
    Steps π (bad I) n ∧ Modules.Invertible (extendIdeal π I).asModule :=
  ⟨a.seq.steps subset_rfl,a.invertible⟩

end Example12

section Example13
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing SurfaceDescent SurfaceDescent.Curve
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {W E : Set R.space}
example (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    (hw : Codimension.Hypersurface R W) : ∃ n, TBound R W x n := by
  obtain ⟨_,q⟩ := of_hypersurface hw x
  exact q.bound h hd

example (h : IsComplexManifold R) (hd : ModeledAt R x 2) :
    TBound R W x 0 ↔ LinearAt R W x := TBound.zero h hd

example (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : AnalyticSubset R W) (hx : x ∈ W) (hs : ¬ LinearAt R W x)
    (hb : TBound R W x (n+1)) (z : (blowup h hp).space)
    (hz : (blowdown h hp).val.base z = x) :
    TBound (blowup h hp) (strict (blowdown h hp) {x} W) z n :=
  TBound.above h hp hw hx z hz hs hb

example (b : Over π E) (hw : AnalyticSubset R W) (hy : π.val.base y ∉ E)
    (t : TBound R W (π.val.base y) n) : TBound T (strict π E W) y n :=
  t.away b hw hy

end
end Example13
