import ANNS.ChapterIII.HypersurfaceResolution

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

example (d : Synced (A := A) Γ p) (w : Γ.Fixed Z) (a : Z ⊆ locus A.ideal 2) :
    p.val.base ⁻¹' (p.val.base '' (A.embed.val.base ⁻¹' Z)) = A.embed.val.base ⁻¹' Z :=
  d.saturated w a

example (d : Synced (A := A) Γ p) [LocallyRingedSpace.IsOpenImmersion α.val]
    (i : (A.pull α).carrierSpace ⟶ A.carrierSpace)
    (k : i ≫ A.embed = (A.pull α).embed ≫ α) :
    Synced (A := A.pull α) (Γ.carry α) (i ≫ p) := d.chart i k

example (d : Synced (A := A) Γ p)
    (b : Stage α Z) (a : Γ.Fixed Z) (hS : IsComplexManifold S)
    (c : (Γ.carry α).Keeps G) (f : locus G.ideal 2 ⊆ α.val.base ⁻¹' locus A.ideal 2)
    (e : g ≫ A.embed = G.embed ≫ α)
    (v : OpenSheets.Lift p β g X q') :
    Synced (A := G) (Γ.carry α) q' :=
  d.blow b a hS c f e v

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


example (m : MaximalOrder A.ideal n) (hn : 0 < n)
    (hc : IsCompact (locus A.ideal n)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      r.Unrestricted ∧ r.Ends A n ∅ :=
  m.clear_compact h hn hc

example (hR : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    [LocallyRingedSpace.IsOpenImmersion π.val] (p : singular R ⊆ range π.val.base)
    (c : T ⟶ S) (b : ClosedEmbedding.Presentation c)
    (w : Codimension.Hypersurface S (range c.val.base)) :
    ∃ (G : LocRingSpC) (φ : G ⟶ R), LogResolution (singularIdeal R) φ :=
  log_of_hypersurface_near hR hr hc π p b w

example (hR : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    (c : R ⟶ S) (b : ClosedEmbedding.Presentation c)
    (w : Codimension.Hypersurface S (range c.val.base)) :
    FiniteResolution R := hypersurface_2_72 hR hr hc c b w

example (w : Codimension.Hypersurface R Z) (hc : IsCompact (singular (vanishing R Z).object)) :
    FiniteResolution (vanishing R Z).object := hypersurface_model_2_72 w hc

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

example (v : Modules.Invertible A.ideal.asModule) (b : Stage π Z)
    (hn : 0 < n) (w : MaximalOrder A.ideal n) (e : AlongCenter A.ideal Z n) :
    strict π Z A.ideal.support = (A.up b e).ideal.support :=
  strict_at_maximum h v b hn w e

example (v : Modules.Invertible A.ideal.asModule) (b : Stage π Z)
    (hn : 0 < n) (w : MaximalOrder A.ideal n) (e : AlongCenter A.ideal Z n)
    (d : Dense (A.embed.val.base ⁻¹' Zᶜ)) :
    ∃ q : (A.up b e).carrierSpace ⟶ A.carrierSpace,
      q ≫ A.embed = (A.up b e).embed ≫ π ∧ Stage q (A.embed.val.base ⁻¹' Z) :=
  strict_stage h v b hn w e d

example (f : r.Follow A n D) (p : r.Unrestricted) (hn : 0 < n) (w : MaximalOrder A.ideal n)
    (v : Modules.Invertible A.ideal.asModule) (u : AnalyticSubset A.carrierSpace W)
    (d : Dense Wᶜ) (c : A.embed.val.base ⁻¹' locus A.ideal n ⊆ W) :
    ∃ q : D.carrierSpace ⟶ A.carrierSpace, q ≫ A.embed = D.embed ≫ π ∧ Steps q W k :=
  f.strict_steps h p hn w v u d c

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

example (u : OpenSheets π) (hR : IsComplexSpace R) (hr : Reduced R)
    (a : IsClosed K) (d : Dense Kᶜ) (c : K ⊆ range π.val.base) (e : Z ⊆ K)
    (t : Stage ρ (π.val.base ⁻¹' Z)) :
    ∃ (L : LocRingSpC) (l : L ⟶ R) (q : S ⟶ L), OpenSheets.Lift π l ρ Z q :=
  u.descend_stage hR hr a d c e t

example (v : OpenSheets.Lift π l ρ Z q) (e : π.val.base y = l.val.base o) :
    ∃! z : S.space, ρ.val.base z = y ∧ q.val.base z = o := by
  obtain ⟨z,hz⟩ := v.point e
  exact ⟨z,hz,fun z' hz' => v.unique (hz'.1.trans hz.1.symm) (hz'.2.trans hz.2.symm)⟩

example (v : OpenSheets.Lift π l ρ Z q) (u : K ⊆ π.val.base '' X) :
    OpenSheets q ∧ l.val.base ⁻¹' K ⊆ q.val.base '' (ρ.val.base ⁻¹' X) :=
  ⟨v.local_iso,v.cover_target u⟩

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

open AnalyticGeometry.Codimension Crossings
variable {Γ : Comparisons R}

open Reduction Monomial.Separation

example : PrincipalizationInput := Marked.principalization_input

example : PrincipalizationWithGluing := Marked.principalization_with_gluing

example (hi : I.IsCoherent) (hn : NonzeroOnComponents I) (K : Set R.space)
    (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ LocalConstruction I U :=
  Marked.principalization_input h I hi hn K hc

example (hR : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) (g : IsComplexManifold T)
    (s : Steps π (singular R) n) :
    ∃ (S : LocRingSpC) (ψ : S ⟶ T),
      LogResolution (extendIdeal π (singularIdeal R)) ψ ∧
      LogResolution (singularIdeal R) (ψ ≫ π) :=
  Marked.refine_singular hR hr hc g s

example (hR : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    FiniteResolution R ↔ ∃ (T : LocRingSpC) (π : T ⟶ R),
      IsComplexManifold T ∧ Nonempty (Tower π (singular R)) :=
  Marked.finite_iff_tower hR hr hc

end
end Example4
