module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import ANNS.ChapterIII.NormalizationTheorem
public import ANNS.ChapterIII.TangentDimension
public import ANNS.ChapterIII.FiniteMapDimension

/-! # ANNS III.2.142 via III.2.167. Normal local rings in dimension at most one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


variable {T S : LocRingSpC} {Z : Set R.space}

open Dimension IsLocalRing Normalization
variable {x : R.space}

theorem regular_generators (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsDomain O] [IsIntegrallyClosed O] (hd : ringKrullDim O ≤ 1) :
    ∃ d : ℕ, ringKrullDim O = d ∧ ∃ t : Fin d → O,maximalIdeal O = Ideal.span (range t) := by
  by_cases hz : ringKrullDim O ≤ 0
  · let _ : Ring.KrullDimLE 0 O := Ring.krullDimLE_iff.mpr (by simpa using hz)
    have hf : IsField O := Ring.KrullDimLE.isField_of_isDomain
    refine ⟨0,by simpa using ringKrullDim_eq_zero_of_isField hf,Fin.elim0,?_⟩
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hf,Set.range_eq_empty,Ideal.span_empty]
  have he : ringKrullDim O = 1 := le_antisymm hd (Order.succ_le_of_lt (lt_of_not_ge hz))
  let _ : Ring.KrullDimLE 1 O := Ring.krullDimLE_iff.mpr (by simpa using hd)
  let _ : Ring.DimensionLEOne O :=
    ⟨fun {P} hp hi => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance P hp hi⟩
  let _ : IsDedekindRing O := IsDedekindRing.mk
  let _ : IsDedekindDomain O := IsDedekindDomain.mk
  let t := Submodule.IsPrincipal.generator (maximalIdeal O)
  refine ⟨1,by simpa using he,fun _ => t,?_⟩
  rw [Set.range_const]
  exact (Submodule.IsPrincipal.span_singleton_generator _).symm

theorem regular_at (h : IsComplexSpace R) (hn : NormalPoint R x) (hd : localDim R x ≤ 1) :
    ∃ d : ℕ, localDim R x = d ∧
      ∃ t : Fin d → LocalRing R x,maximalIdeal (LocalRing R x) = Ideal.span (range t) := by
  let _ := h.noetherian x
  let _ := hn.1
  let _ := hn.2
  exact regular_generators _ hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization