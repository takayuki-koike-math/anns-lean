module

public import ANNSUedaBridge.AdicMapLimit
public import ANNS.ChapterI.FormalPowerSeriesFiltration
public import ANNS.ChapterI.PowerSeriesCompletion
public import Mathlib.Algebra.MvPolynomial.Division

/-! # ANNS IV.2.10. Coordinates transverse to a section -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open Function MvPolynomial
open FormalPrinciple.Change
variable {σ A B : Type} [CommRing A] [CommRing B]

/-- A coefficient ring, coordinates, and the operations of setting
one variable or the whole block to zero. -/
structure Block (σ A B : Type) [CommRing A] [CommRing B] where
  incl : B →+* A
  constant : A →+* B
  w : σ → A
  zeroAt : σ → A →+* A
  split : ∀ b, constant (incl b) = b
  kernel : RingHom.ker constant = Ideal.span (range w)
  regular : ∀ i, Injective (fun a : A => w i * a)
  difference : ∀ i a, ∃ b, a - zeroAt i a = w i * b
  coefficients : ∀ i b, zeroAt i (incl b) = incl b
  vanish : ∀ i, zeroAt i (w i) = 0
  other : ∀ i j, j ≠ i → zeroAt i (w j) = w j

namespace Block

variable (D : Block σ A B)

abbrev ideal := Ideal.span (range D.w)

abbrev polynomials : MvPolynomial σ B →+* A := eval₂Hom D.incl D.w

theorem var_mem (i : σ) : D.w i ∈ D.ideal := Ideal.subset_span (mem_range_self i)

theorem constant_var (i : σ) : D.constant (D.w i) = 0 :=
  RingHom.mem_ker.mp (D.kernel.symm ▸ D.var_mem i)

theorem zeroAt_mem (i : σ) {a : A} (ha : a ∈ D.ideal) : D.zeroAt i a ∈ D.ideal := by
  obtain ⟨b,hb⟩ := D.difference i a
  have w : a - D.zeroAt i a ∈ D.ideal := hb.symm ▸ D.ideal.mul_mem_right b (D.var_mem i)
  exact sub_sub_cancel a (D.zeroAt i a) ▸ D.ideal.sub_mem ha w

theorem poly_constant (p : MvPolynomial σ B) :
    D.constant (D.polynomials p) = constantCoeff p := by
  have eq : D.constant.comp D.polynomials = (constantCoeff : MvPolynomial σ B →+* B) := by
    ext
    · simp only [RingHom.comp_apply,polynomials,eval₂Hom_C,D.split,constantCoeff_C]
    · simp only [RingHom.comp_apply,polynomials,eval₂Hom_X',D.constant_var,constantCoeff_X]
  exact DFunLike.congr_fun eq p

theorem poly_map :
    (idealOfVars σ B).map D.polynomials = D.ideal := by
  rw [idealOfVars,Ideal.map_span,← Set.range_comp]
  simp only [Function.comp_def,polynomials,eval₂Hom_X']

end Block

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
