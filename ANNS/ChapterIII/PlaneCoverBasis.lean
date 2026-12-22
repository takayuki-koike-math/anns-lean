module

public import ANNS.ChapterIII.PlaneCoverRank
public import ANNS.ChapterIII.CurveFullPeriods

/-! # ANNS III.2, p. 515. Orienting a period basis in the upper half plane. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

theorem raw_basis :
    ∃ u v : ℂ, u ≠ 0 ∧ (v/u).im ≠ 0 ∧
      ∀ z : ℂ,z ∈ L ↔ ∃ i j : ℤ,z = (i:ℂ)*u + (j:ℂ)*v := by
  let _ := ZLattice.module_finite ℝ L
  let _ := ZLattice.module_free ℝ L
  let b : Module.Basis (Fin 2) ℤ L :=
    (Module.finBasis ℤ L).reindex (finCongr ((ZLattice.rank ℝ L).trans Complex.finrank_real_complex))
  let c := b.ofZLatticeBasis ℝ L
  have hu : (b 0).val ≠ 0 := by rw [← b.ofZLatticeBasis_apply ℝ L]; exact c.ne_zero 0
  refine ⟨b 0,b 1,hu,?_,?_⟩
  · intro he
    let a := (b 1).val/(b 0).val
    have ha : (a.re:ℂ) = a := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact he.symm)
    have he' : a.re • c 0 = c 1 := by
      change a.re • (b.ofZLatticeBasis ℝ L 0) = b.ofZLatticeBasis ℝ L 1
      rw [b.ofZLatticeBasis_apply ℝ L,b.ofZLatticeBasis_apply ℝ L,Complex.real_smul,ha]
      exact div_mul_cancel₀ _ hu
    have ht := congrArg (fun x => c.repr x 1) he'
    change c.repr (a.re • c 0) 1 = c.repr (c 1) 1 at ht
    rw [map_smul] at ht
    simp at ht
  intro z
  constructor
  · intro hz
    let x : L := ⟨z,hz⟩
    have he := b.sum_repr x
    rw [Fin.sum_univ_two] at he
    refine ⟨b.repr x 0,b.repr x 1,?_⟩
    simpa only [Submodule.coe_add,Submodule.coe_smul_of_tower,zsmul_eq_mul] using
      congrArg Subtype.val he.symm
  rintro ⟨i,j,rfl⟩
  rw [← zsmul_eq_mul,← zsmul_eq_mul]
  exact L.add_mem (L.smul_mem i (b 0).property) (L.smul_mem j (b 1).property)

theorem periods_basis :
    ∃ u τ : ℂ,u ≠ 0 ∧ 0 < τ.im ∧
      ∀ z : ℂ,z ∈ L ↔ ∃ i j : ℤ,z = u*((i:ℂ) + (j:ℂ)*τ) := by
  obtain ⟨u,v,hu,hτ,h⟩ := raw_basis L
  have h' (z : ℂ) : z ∈ L ↔ ∃ i j : ℤ,z = u*((i:ℂ) + (j:ℂ)*(v/u)) := by
    rw [h]
    have e (i j : ℤ) : (i:ℂ)*u+(j:ℂ)*v = u*((i:ℂ) + (j:ℂ)*(v/u)) := by field_simp
    simp_rw [e]
  rcases hτ.lt_or_gt with hn|hp
  · refine ⟨u,-(v/u),hu,by simpa,fun z => ?_⟩
    rw [h']
    constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨i,-j,by simp⟩
  exact ⟨u,v/u,hu,hp,h'⟩

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
