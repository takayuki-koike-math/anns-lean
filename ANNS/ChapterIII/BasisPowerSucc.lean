module

public import ANNS.ChapterIII.BasisPowerZero

/-! # Adjoining a coordinate to a finite analytic power. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
open Resolution.StrictBlowup ANNS.ChapterIII.ComplexGeometry.Atlas

variable {n : ℕ}

def cons (n : ℕ) (Z : Type) [TopologicalSpace Z] :
    (Z × (Fin n → Z)) ≃ₜ (Fin (n+1) → Z) where
  toEquiv := Fin.consEquiv (fun _ => Z)
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j =>
      change Continuous (fun z : Z × (Fin n → Z) => Fin.cons (α:=fun _ => Z) z.1 z.2 j.succ)
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

def Power.succ (P : Power (Fin n) R) (D : Resolution.StrictBlowup.Product.Data R P.obj) :
    Power (Fin (n+1)) R := by
  let t : Fin (n+1) → (D.obj ⟶ R) :=
    Fin.cons D.left (fun i => D.right ≫ P.coord i)
  let b := D.homeo.trans (((Homeomorph.refl R.space).prodCongr P.chart).trans
    (cons n R.space))
  refine ⟨D.obj,D.complex,D.reduced,t,b,?_,?_⟩
  · intro x i
    change Fin.cons (α:=fun _ => R.space) (D.left.val.base x) (P.chart (D.right.val.base x)) i = (t i).val.base x
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [t,Fin.cons_succ]
      exact P.value _ _
  intro T h f
  obtain ⟨g,hg,hu⟩ := P.universal h (fun i => f i.succ)
  refine ⟨D.pair h (f 0) g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact D.pair_left h _ _
    | succ j => simp only [t,Fin.cons_succ,← Category.assoc,D.pair_right,hg]
  intro q hq
  apply D.ext h
  · rw [D.pair_left]; exact hq 0
  rw [D.pair_right]
  apply hu
  intro i
  rw [Category.assoc]
  simpa only [t,Fin.cons_succ] using hq i.succ
end Configuration
end ANNS.ChapterIII.SteinCover.Basis
