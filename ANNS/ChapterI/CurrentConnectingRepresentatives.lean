module

public import ANNS.ChapterI.CurrentMayerVietorisSequence
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! # I.8.53: representatives in the actual LF-current connecting map

This includes target test degree zero. The connecting homomorphism is the
one already constructed using mathlib's long exact homology sequence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory TopologicalSpace

namespace ANNS.EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

theorem cycle_next_zero (p : ℕ) (a : cycles (F := F) U p) :
    (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((complex (F := F) U).d p ((ComplexShape.down ℕ).next p)) a.val=0 := by
  cases p with
  | zero => simp [complex]
  | succ p =>
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (p+1) p from rfl)]
    simp only [complex,ChainComplex.of_d]
    exact a.property

def homologyClass (p : ℕ) (a : cycles (F := F) U p) : (complex (F := F) U).homology p :=
  ((complex (F := F) U).homologyπ p).hom ((complex (F := F) U).cyclesMk a.val ((ComplexShape.down ℕ).next p) rfl
    (cycle_next_zero U p a))

end ANNS.EuclideanCurrents

namespace ANNS.CurrentMayerVietoris
open EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (U V : Opens E)

theorem connecting_cycle (p : ℕ)
    (b : Current (F := F) U (p+1) × Current (F := F) V (p+1))
    (c : Current (F := F) (U ⊔ V) p)
    (hc : pairRestriction U V p c=pairD U V p b) : c ∈ cycles (F := F) (U ⊔ V) p := by
  cases p with
  | zero => trivial
  | succ p =>
    change differential (U ⊔ V) p c=0
    apply (short_exact (F := F) U V p).1
    rw [map_zero,← pairRestriction_d,hc]
    apply Prod.ext
    · exact ContinuousDualComplex.differential_square
        (fun k ↦ ExteriorDerivative.testD E F k U)
        (fun k ↦ ExteriorDerivative.testD_comp_testD E F k U) p b.1
    · exact ContinuousDualComplex.differential_square
        (fun k ↦ ExteriorDerivative.testD E F k V)
        (fun k ↦ ExteriorDerivative.testD_comp_testD E F k V) p b.2

theorem connecting_homologyClass (p : ℕ) (a : cycles (F := F) (U ⊓ V) (p+1))
    (b : Current (F := F) U (p+1) × Current (F := F) V (p+1))
    (c : cycles (F := F) (U ⊔ V) p)
    (hb : difference U V (p+1) b=a.val) (hc : pairRestriction U V p c.val=pairD U V p b) :
    (connecting U V p).hom (homologyClass (U ⊓ V) (p+1) a)=homologyClass (U ⊔ V) p c := by
  have hx : (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((complex (F := F) (U ⊓ V)).d (p+1) p) a.val=0 := by
    simp only [complex,ChainComplex.of_d]
    exact a.property
  have hb' : (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((shortComplex (F := F) U V).g.f (p+1)) b=a.val := hb
  have hc' : (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((shortComplex (F := F) U V).f.f p) c.val=
        (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
          ((pairComplex (F := F) U V).d (p+1) p) b := by
    simp only [pairComplex,ChainComplex.of_d]
    exact hc
  exact (shortComplex_shortExact (F := F) U V).δ_apply (p+1) p rfl a.val hx b hb' c.val hc'
    ((ComplexShape.down ℕ).next p) rfl

end ANNS.CurrentMayerVietoris
