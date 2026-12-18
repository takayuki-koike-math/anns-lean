module

public import Oka.ForsterEquations
public import Oka.IdealSteinReduced

/-! Set-theoretic global equations on Stein spaces, with each equation in the full defining ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

open First
open _root_.Oka.Grauert.Nullstellensatz

theorem equations (H : IsStein X.A) (D : ChartsLE X d) (F : ClosedIdeal X) :
    ∃ s : Fin (d+1) → Coeff X.R ⊤,
      (∀ k, s k ∈ IdealFamily.sections F.ideal) ∧ zeroSet X.T s = F.locus := by
  let C := (Forster.cover H X.coherent D (unit_bound X)).some
  obtain ⟨s,hs,l⟩ := C.same_zeros (ideals X F.ideal)
  refine ⟨s,fun k => (holds_ideals _ _).mp (hs k),?_⟩
  have e := F.finite.global_zeros X.T X.scalars H X.coherent
  refine Eq.trans ?_ e
  ext x
  refine (l x).trans ⟨fun t u => t u.val ((holds_ideals _ _).mpr u.property),
    fun t u m => t ⟨u,(holds_ideals _ _).mp m⟩⟩

theorem proper_zeros (H : IsStein Y.A) (D : ChartsLE Y d) (f : X ⟶ Y)
    (h : IsProperMap f.base) :
    ∃ s : Fin (d+1) → Coeff Y.R ⊤,
      (∀ k, Transfer.pull f.lift.σ ⊤ (s k) = 0) ∧ zeroSet Y.T s = Set.range f.base := by
  obtain ⟨s,hs,u⟩ := equations H D (ProperImage.ideal f h)
  refine ⟨s,fun k => ?_,u.trans (ProperImage.locus f h)⟩
  apply GermFamily.germ_ext
  intro x
  rw [map_zero]
  refine (pullAt_global f.lift x.val (s k)).symm.trans ?_
  exact ProperImage.to_kernel f x.val ((IdealFamily.mem_sections _).mp (hs k) (f.base x.val))
end Oka.Grauert.Forster
