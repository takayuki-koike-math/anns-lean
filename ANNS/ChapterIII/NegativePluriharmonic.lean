module

public import ANNS.ChapterIII.TripleIntrinsic
public import ANNS.ChapterIII.PluriharmonicRegularPoint

/-! # ANNS III.2.92. A negative answer on the reduced plane triple point. Both signs have continuous global ambient extensions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open Hypersurface

namespace Triple

theorem no_pluriharmonic : ¬ Extends (base space) ph valueFn origin :=
  fun h ↦ no_C1 (ph_C1 h)

theorem singular : SingularAt J.object origin :=
  fun hn ↦ no_pluriharmonic (ph_regular isReduced hn (psh_both.1 _ trivial) (psh_both.2 _ trivial))

theorem continuous : Continuous valueFn :=
  Plurisubharmonic.TriplePoint.trace_cont.comp presentation.embedding.continuous

theorem counterexample :
    ∃ (R : LocRingSpC) (h : IsComplexSpace R) (f : R.space → ℝ) (a : R.space),
      Reduced R ∧ SingularAt R a ∧ Continuous f ∧
      PshOn (base h) (Plane.ofReal f) univ ∧ PshOn (base h) (Plane.ofReal (-f)) univ ∧
      ¬ CkAt (base h) 1 f a :=
  ⟨J.object,space,valueFn,origin,isReduced,singular,continuous,psh_both.1,psh_both.2,no_C1⟩

end Triple

/-- The quantifiers of Question III.2.92, including the freedom to choose a new local
embedding of the reduction. The witness to the failure is already reduced. -/
theorem question_2_92 :
    ¬ ∀ (R : LocRingSpC) (h : IsComplexSpace R) (f : R.space → ℝ),
      PshOn (base h) (Plane.ofReal f) univ → PshOn (base h) (Plane.ofReal (-f)) univ →
      ∀ x : R.space, ∃ (a : Space.Patch (red h) ((topology R).symm x))
        (Ω : Set (H a.dim)) (w : H a.dim → ℝ), IsOpen Ω ∧ a.ClosedIn Ω ∧
          Pluriharmonic.On Ω (lift w) ∧ EqOn (f ∘ topology R) (w ∘ a.j) a.base := by
  intro yes
  obtain ⟨R,h,f,a,_,_,_,hp,hn,hc⟩ := Triple.counterexample
  exact hc (ph_C1 ((closed_ph h).mpr (yes R h f hp hn a)))

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
