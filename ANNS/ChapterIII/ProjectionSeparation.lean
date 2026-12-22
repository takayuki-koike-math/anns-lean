module

public import ANNS.ChapterIII.ProjectionLogFormula
public import ANNS.ChapterIII.HorizontalTests

/-! # ANNS III.2.99. Every nonzero direction occurs and transverse tests separate all matrix currents -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation

variable {h a C K} {q : R.space} {f : Sections R.space ⊤}

open Bidegree.MeasureCoefficients Hypersurface
variable {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem exists_split_dir (v : H n) (hv : v ≠ 0) :
    ∃ β : H n ≃L[ℂ] ℂ × H (n-1),dir β = v := by
  have hn : 0 < n := by
    by_contra h
    have hi : n = 0 := by omega
    subst n
    exact hv (Subsingleton.elim _ _)
  let e : (ℂ × H (n-1)) ≃ₗ[ℂ] H n := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,Module.finrank_self]
    simp only [H,Module.finrank_pi,Fintype.card_fin]
    omega)
  let w := e (1,0)
  have hw : w ≠ 0 := fun he ↦ (show ((1,0) : ℂ × H (n-1)) ≠ (0,0) by simp)
    (e.injective (he.trans (map_zero e).symm))
  let j := LinearEquiv.toSpanNonzeroSingleton ℂ (H n) w hw
  let k := LinearEquiv.toSpanNonzeroSingleton ℂ (H n) v hv
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans k)
  refine ⟨(e.trans g).toContinuousLinearEquiv.symm,?_⟩
  have h₁ := hg (j 1)
  rw [LinearEquiv.trans_apply,j.symm_apply_apply] at h₁
  change g w = v
  simpa only [j,k,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using h₁.symm

variable {Ω : Opens (H n)}

abbrev Matrix11 (Ω : Opens (H n)) := Matrix (Fin n) (Fin n) (Bidegree.Current Ω)

theorem projection_separates {P Q : Matrix11 Ω}
    (he : ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test Ω),
      Positivity.value (matrixOf P φ) (dir β) = Positivity.value (matrixOf Q φ) (dir β)) :
    P = Q := by
  have hx (φ : Bidegree.Test Ω) (v : H n) :
      Positivity.value (matrixOf P φ) v = Positivity.value (matrixOf Q φ) v := by
    by_cases hv : v = 0
    · simp [hv,Positivity.value]
    obtain ⟨β,rfl⟩ := exists_split_dir v hv
    exact he β φ
  apply Matrix.ext
  intro i j
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  exact (polar_value (matrixOf P φ) i j).symm.trans ((congrArg Bidegree.MeasureCoefficients.polar
    (funext fun k ↦ hx φ (polarVec i j k))).trans (polar_value (matrixOf Q φ) i j))

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
