import ANNS.ChapterIII.NormalizationAndImages

/- The constructions and conclusions of III.2.167 use ANNS objects and morphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

variable {R : LocRingSpC} (h : IsComplexSpace R) (r : Reduced R)
include h r

example : Coherent (sheaf h r) ∧ ∃ (Y : LocRingSpC) (q : Y ⟶ R), IsNormalization h r q :=
  third_coherence h r

example (U : Opens R.space) (s : Sections R.space (window R U)) :
    LocallyBounded s ↔ ∃! t : Sec (sheaf h r) U, Represents h r t s :=
  section_iff h r s

example (y : (space h r).space) :
    IsDomain (LocalRing (space h r) y) ∧ IsIntegrallyClosed (LocalRing (space h r) y) :=
  (normalization h r).normal y

example :
    ∃ (Y : LocRingSpC) (_ : IsComplexSpace Y) (q : Y ⟶ R),
      NormalSpace Y ∧ Function.Surjective q.val.base ∧ IsProperMap q.val.base ∧
      (∀ x, (q.val.base ⁻¹' {x}).Finite) ∧
      Nonempty ((Modules.direct (ThickModel.ringed q)).obj
        (SheafOfModules.unit (structureSheaf Y)) ≅ sheaf h r) ∧
      IsomorphismOver q (normalLocus h r) := by
  obtain ⟨_,Y,q,n⟩ := third_coherence h r
  exact ⟨Y,n.complex,q,n.normal,n.onto,n.finite.1,n.finite.2,n.direct,n.overNormal⟩

example (U : Opens R.space) (k : ∀ x ∈ U, NormalPoint R x) :
    ∃ e : (space h r).restrict (preimage h r U) ≅ R.restrict U,
      e.hom ≫ LocRingSpC.inclusion R U =
        LocRingSpC.inclusion (space h r) (preimage h r U) ≫ ν h r :=
  over_open h r k

end

/- III.2.168. This is the normalization predicate of III.2.167, and the literal ANNS stalk map. -/
noncomputable section
open CategoryTheory ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

example : Normalization.IsNormalization cusp_complex reduced ν := intrinsic

example {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0) :
    Oka.HolGerm.ofFun g h ∈ Set.range
      (stalk.toRingHom.comp (ν.val.stalkMap (point 0)).hom) ↔ HasDerivAt g 0 0 :=
  stalk_range h

example :
    Continuous parameter ∧ (∀ x, Oka.Grauert.Normalize.Weak functions x parameter) ∧
      ¬ Oka.Grauert.Normalize.Hol functions Oka.Grauert.Normalize.Cuspidal.origin parameter :=
  weak_example

end

/- Both morphisms and the natural sheaf isomorphism in the notation of ANNS. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization

variable {X S : LocRingSpC} (h : IsComplexSpace X) (s : IsComplexSpace S)
variable (f : X ⟶ S) (p : IsProperMap f.val.base)
include h s p

example :
    ∃ (Y : LocRingSpC) (_ : IsComplexSpace Y) (π : X ⟶ Y) (ν : Y ⟶ S),
      π ≫ ν = f ∧ IsProperMap π.val.base ∧ Function.Surjective π.val.base ∧
      (∀ y, IsConnected (π.val.base ⁻¹' {y})) ∧
      Atlas.Ramification.FiniteMap ν ∧
      IsIso (ANNS.ChapterII.Ringed.sharp (ThickModel.ringed π)) := by
  obtain ⟨Y,π,ν,t⟩ := factorization h s f p
  exact ⟨Y,t.complex,π,ν,t.factor,t.proper,t.onto,t.connected,t.finite,t.structure_iso⟩

example :
    ∃ (Y : LocRingSpC) (π : X ⟶ Y) (ν : Y ⟶ S), IsFactorization f π ν ∧
      ∀ V : Opens Y.space, Function.Bijective (π.val.c.app (op V)) := by
  obtain ⟨Y,π,ν,t⟩ := factorization h s f p
  exact ⟨Y,π,ν,t,(iso_iff_bijective π).mp t.structure_iso⟩

end

/- Proper mapping for the original sheaf map and for a subset. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {X S : LocRingSpC} (h : IsComplexSpace X) (s : IsComplexSpace S)
variable (f : X ⟶ S) (p : IsProperMap f.val.base)
include h s

example {E : Set X.space} (e : AnalyticSubset X E)
    (u : IsProperMap (fun x : E ↦ f.val.base x.val)) :
    AnalyticSubset S (f.val.base '' E) :=
  analytic_proper_image f h s e u

include p

example : AnalyticSubset S (Set.range f.val.base) :=
  analytic_proper_range f h s p

end

/- III.2.172. The projective zero set and a representative-free test of each point. -/
noncomputable section
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.ProjectiveAtlas
open scoped Classical LinearAlgebra.Projectivization

variable {n : ℕ} {A : Set (ℙ ℂ (H (n+1)))}

example (h : (standard n).AnalyticSubset A) :
    ∃ (r : ℕ) (P : Fin r → MvPolynomial (Fin (n+1)) ℂ),
      (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      ∀ (v : Fin (n+1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ A ↔
        ∀ i, MvPolynomial.eval v (P i) = 0 :=
  Chow.coordinates h

example (h : AnalyticGeometry.AnalyticSubset (standard n).object A) :
    ∃ (r : ℕ) (P : Fin r → MvPolynomial (Fin (n+1)) ℂ),
      (∀ i, ∃ d, (P i).IsHomogeneous d) ∧ A = Chow.zeros P :=
  Chow.ringed h

end
