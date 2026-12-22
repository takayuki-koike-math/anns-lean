module

public import ANNS.ChapterIII.CupCoarseComparison

/-! # One cycle for the entire Picard pairing -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext

variable {K : Type} {f : K → Factor A} {X : SSet.{0}}

variable [T2Space M] [CompactSpace M] {T : Type} [Fintype T]
    (b : A.Pure n) (R : OrientedCells A (2*n) Y T)

/-- The same singular cycle is used for every tuple of Picard classes. -/
def fixedValue (L : Fin n → Picard.Classes A.object) : ℤ :=
  R.fundamentalValue (classProduct A L)

section
variable [MeasurableSpace M] [BorelSpace M] {b} (g : Fundamental.Metric b)

theorem fixedValue_curvature (f : Fin n → Factor A) :
    (fixedValue R (fun i => Line.cl (f i).obj) : ℂ) = topNumber g f :=
  (formula_203_coarse (space A) g f R).symm

theorem fixedValue_cast (L : Fin n → Picard.Classes A.object) :
    (fixedValue R L : ℂ) = topNumber g (equipped A ∘ L) := by
  simpa only [Function.comp_apply,equipped_class] using
    fixedValue_curvature R g (equipped A ∘ L)

include R in
theorem integral_exists_fixed (f : Fin n → Factor A) :
    ∃! m : ℤ,topNumber g f = (m : ℂ) :=
  ⟨_,(fixedValue_curvature R g f).symm,fun _ e =>
    Int.cast_injective (α:=ℂ) (e.symm.trans (fixedValue_curvature R g f).symm)⟩

end

include b in
theorem fixedValue_perm (L : Fin n → Picard.Classes A.object) (σ : Equiv.Perm (Fin n)) :
    fixedValue R (L ∘ σ) = fixedValue R L := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply Int.cast_injective (α:=ℂ)
  rw [fixedValue_cast R g,fixedValue_cast R g]
  exact ChernProduct.formula_203 g (equipped A ∘ L) σ

include b in
theorem fixedValue_add (L : Fin n → Picard.Classes A.object) (i : Fin n)
    (u v : Picard.Classes A.object) :
    fixedValue R (update L i (u+v)) =
      fixedValue R (update L i u) + fixedValue R (update L i v) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let _ := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let g := Tangent.Hermitian.choose b
    let σ := Equiv.swap (0 : Fin (n+1)) i
    let r := List.ofFn (fun j : Fin n => equipped A (L (σ j.succ)))
    have hv (t : Picard.Classes A.object) :
        List.ofFn (equipped A ∘ (update L i t ∘ σ)) = equipped A t :: r := by
      have hs : σ 0 = i := Equiv.swap_apply_left _ _
      rw [List.ofFn_succ,Function.comp_apply,Function.comp_apply,hs,update_self]
      congr 1
      apply congrArg List.ofFn
      funext j
      exact congrArg (equipped A)
        (update_of_ne (fun hh => Fin.succ_ne_zero j (σ.injective (hh.trans hs.symm))) _ _)
    rw [← fixedValue_perm b R (update L i (u+v)) σ,← fixedValue_perm b R (update L i u) σ,
      ← fixedValue_perm b R (update L i v) σ]
    apply Int.cast_injective (α:=ℂ)
    simp only [Int.cast_add,fixedValue_cast R g,topNumber,hv]
    exact (ChernProduct.Trace.manifold g).head_add r
      (cl_add (space A) (equipped A u) (equipped A v) (equipped A (u+v))
        (by simp only [equipped_class]))

def fixedPairing :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin n => Picard.Classes A.object) ℤ :=
  MultilinearMap.mk' (fixedValue R) (fixedValue_add b R) fun L i z u =>
    map_zsmul (AddMonoidHom.mk' (fun v => fixedValue R (update L i v))
      (fixedValue_add b R L i)) z u

theorem fixedPairing_ordinary (L : Fin n → Picard.Classes A.object) :
    fixedPairing b R L = R.fundamentalValue (classProduct A L) := rfl

theorem fixedPairing_independent {Y' : SSet.{0}} {T' : Type} [Fintype T']
    (S : OrientedCells A (2*n) Y' T') : fixedPairing b R = fixedPairing b S := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply MultilinearMap.ext
  intro L
  exact Int.cast_injective (α:=ℂ) ((fixedValue_cast R g L).trans (fixedValue_cast S g L).symm)

theorem fixedPairing_eq (ht : Triangulable A (2*n)) :
    fixedPairing b R = pairing b ht := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply MultilinearMap.ext
  intro L
  exact Int.cast_injective (α:=ℂ) ((fixedValue_cast R g L).trans (pairing_cast ht g L).symm)

end ANNS.ChapterIII.IntersectionCup
