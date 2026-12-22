import ANNS.ChapterIII.ExceptionalSets

/- III.2.182 and 184, on the original structure sheaf with arbitrary nilpotents. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

variable {R : LocRingSpC} (h : IsComplexSpace R) (d : HolomorphicallyConvex R)
include h d

example : ∃ (T : LocRingSpC) (f : R ⟶ T), IsComplexSpace T ∧ SteinSpace T ∧
    IsProperMap f.val.base ∧ Function.Surjective f.val.base ∧
    IsIso (ANNS.ChapterII.Ringed.sharp (ThickModel.ringed f)) ∧
    (∀ y, IsConnected (f.val.base ⁻¹' {y})) ∧
    ∀ (S : LocRingSpC) (g : R ⟶ S), IsReduction g → ∃! e : T ≅ S, f ≫ e.hom = g := by
  obtain ⟨T,f,p,o,b,_,u⟩ := remmert_unique h d
  exact ⟨T,f,p.complex,p.stein,p.proper,o,p.structure_iso,b,u⟩

example (x : R.space) :
    IsCompact (equalValues R x) ∧ AnalyticSubset R (equalValues R x) ∧
      IsConnected (equalValues R x) :=
  fibre_general h d x

end

/- III.2.185. No global coordinates, nonsingularity or positivity assumption on the dimension. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic Plurisubharmonic.Space
open scoped ContDiff


variable {R T : LocRingSpC} (h : IsComplexSpace R) (k : IsComplexSpace T)
    {f : R ⟶ T} {D : Set T.space}

example (r : Reduced R) (u : StronglyOneComplete k) (p : IsProperMap f.val.base)
    (d : D.Finite) (a : Outside f D) :
    ∃ v : R.space → ℝ, CkOn (Potentials.base h) ∞ v univ ∧
      CkPshOn (Potentials.base h) 2 v univ ∧
      CkStrictOn (Potentials.base h) 2 v (f.val.base ⁻¹' D)ᶜ ∧
      (∀ c, IsCompact (closure {x | v x < c})) ∧
      (∀ x, 0 ≤ v x) ∧ v ⁻¹' {0} = f.val.base ⁻¹' D := by
  obtain ⟨v,t⟩ := exhaustion h k r u p d a
  exact ⟨v,t.smooth,t.psh,t.strict,t.exhausts,t.nonneg,Set.ext t.zero⟩

example (r : Reduced R) (u : StronglyOneComplete k) (p : IsProperMap f.val.base)
    (d : D.Finite) (a : Outside f D) (V : Opens R.space)
    (i : f.val.base ⁻¹' D ⊆ (V : Set R.space)) :
    ∃ v : R.space → ℝ, Normalized h (f.val.base ⁻¹' D) v ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        f.val.base ⁻¹' D ⊆ {x : R.space | v x < ε} ∧
        IsCompact (closure {x | v x < ε}) ∧ closure {x | v x < ε} ⊆ V := by
  obtain ⟨v,t⟩ := exhaustion h k r u p d a
  exact ⟨v,t,t.fundamental i⟩

example (s : StronglyOneComplete k) (d : D.Finite) :
    ∃ w : T.space → ℝ, Normalized k D w ∧ CkStrictOn (Potentials.base k) 2 w univ ∧
      ∀ x ∈ D, QuadraticAt (Potentials.base k) w x :=
  normalized_complete s d

end

/- III.2.186 and the degree-one criterion in the proof of III.2.187. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

variable {R : LocRingSpC} {A : Set R.space} (m : IsComplexManifold R) (a : Candidate R A)
include m a

example (b : Basis R A) :
    ∃ (T : LocRingSpC) (f : R ⟶ T), IsComplexSpace T ∧
      IsProperMap f.val.base ∧ Function.Surjective f.val.base ∧
      (f.val.base '' A).Finite ∧ f.val.base ⁻¹' (f.val.base '' A) = A ∧
      IsIso (ANNS.ChapterII.Ringed.sharp (ThickModel.ringed f)) ∧
      (∀ x ∈ A, connectedComponentIn A x = f.val.base ⁻¹' {f.val.base x}) ∧
      ∃ (V : Opens R.space) (U : Opens T.space), (V : Set R.space) = Aᶜ ∧
        (U : Set T.space) = (f.val.base '' A)ᶜ ∧
        ∃ e : R.restrict V ≅ T.restrict U,
          e.hom ≫ LocRingSpC.inclusion T U = LocRingSpC.inclusion R V ≫ f := by
  obtain ⟨_,_,T,f,p⟩ := of_basis m a b
  exact ⟨T,f,p.complex,p.proper,p.onto,p.finite,p.saturated,p.structure_iso,
    fun _ => p.component (example_2_31_i m),p.outside⟩

example : IsExceptional R A ↔ Basis R A := iff_basis m a

example (e : IsExceptional R A) (V : Opens R.space) (i : A ⊆ V) :
    ∃ U : Opens R.space, U ≤ V ∧ A ⊆ U ∧
      ∀ q : ℕ, 0 < q → FiniteDegree (R.restrict U) q :=
  (iff_all_positive m a).mp e V i

end

/- III.2.188 for the exhaustion obtained in III.2.185. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic Plurisubharmonic.Space
open scoped ContDiff


variable {R T : LocRingSpC} (h : IsComplexSpace R) (k : IsComplexSpace T)
    {f : R ⟶ T} {D : Set T.space}

example (r : Reduced R) (u : StronglyOneComplete k) (p : IsProperMap f.val.base)
    (d : D.Finite) (a : Outside f D) :
    RossiBasis h (f.val.base ⁻¹' D) :=
  rossi_basis h k r u p d a

example (r : Reduced R) (p : IsContraction f) (u : StronglyOneComplete p.complex)
    (V : Opens R.space) (i : exceptional f ⊆ (V : Set R.space)) :
    ∃ v : R.space → ℝ, ∃ a : Normalized h (exceptional f) v,
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        closure {x | v x < ε} ⊆ V ∧
        ∀ {M : SheafOfModules.{0} (structureSheaf (R.restrict (sublevel a.continuous ε)))},
          Coherent M → ∀ {q : ℕ}, 0 < q → ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
            (ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi.restriction
              (open_complex h (sublevel a.continuous ε)) (Subtype.val ⁻¹' exceptional f) M μ q) := by
  obtain ⟨v,a,b⟩ := contracted_basis h r p u
  obtain ⟨δ,d,t⟩ := b V i
  exact ⟨v,a,δ,d,fun ε l s => (t ε l s).2.2⟩

example (d : D.Finite) (u : StronglyOneComplete k) :
    ∃ w : T.space → ℝ, ∃ a : Normalized k D w,
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        SteinSpace (T.restrict (sublevel a.continuous ε)) := by
  obtain ⟨w,a,_,q⟩ := normalized_complete u d
  exact ⟨w,a,a.stein_levels d q⟩

end
