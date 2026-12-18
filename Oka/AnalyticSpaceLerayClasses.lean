module

public import Oka.AnalyticSpaceLerayFirst

/-! Simultaneous splitting of the maps from relative Godement cycles to cohomology sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Horseshoe


namespace LeraySplitting
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y) (k : Y ⟶ Z)
variable (M : SheafOfModules.{0} X.R)

def syzygy (M : SheafOfModules.{0} X.R) : ℕ → SheafOfModules.{0} X.R
  | 0 => M
  | q+1 => syzygy (Q M) q

def classes (M : SheafOfModules.{0} X.R) :
    ∀ q, (image f 0).obj (syzygy M q) ⟶ (image f q).obj M
  | 0 => 𝟙 _
  | q+1 => classes (Q M) q ≫ Projection.δ f M q

theorem classes_zero : classes f M 0 = 𝟙 ((image f 0).obj M) := rfl

theorem classes_succ (q : ℕ) :
    classes f M (q+1) = classes f (Q M) q ≫ Projection.δ f M q := rfl

theorem classes_epi (M : SheafOfModules.{0} X.R) (q : ℕ) : Epi (classes f M q) := by
  induction q generalizing M with
  | zero => rw [classes_zero]; infer_instance
  | succ q ih =>
    let _ := ih (Q M)
    rw [classes_succ]
    let _ : Epi (Projection.δ f M q) := BaseSquare.shift_epi X.scalars M q
    infer_instance

def HasLifts (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) : Prop :=
  ∀ q, Nonempty (SplitEpi (classes f M q))

def higherShift (q : ℕ) :
    (image f (q+1)).obj (Q M) ≅ (image f (q+1+1)).obj M :=
  shift f (Godement.row_exact X.scalars M) (Godement.flasque X.scalars M) q

variable {f M}

def HasLifts.first (h : HasLifts f M) : SplitEpi (edge f M) := by
  obtain ⟨s,t⟩ := (h 1).some
  change (image f 1).obj M ⟶ (image f 0).obj (Q M) at s
  change s ≫ 𝟙 ((image f 0).obj (Q M)) ≫ Projection.δ f M 0 = 𝟙 _ at t
  rw [Category.id_comp] at t
  refine ⟨s ≫ (Grauert.zeroth f.lift.σ (Q M)).hom,?_⟩
  change (s ≫ (Grauert.zeroth f.lift.σ (Q M)).hom) ≫
    (Grauert.zeroth f.lift.σ (Q M)).inv ≫ Projection.δ f M 0 = 𝟙 _
  rw [Category.assoc,Iso.hom_inv_id_assoc]
  exact t

theorem HasLifts.next (h : HasLifts f M) : HasLifts f (Q M) := by
  intro q
  cases q with
  | zero =>
    rw [classes_zero]
    exact ⟨⟨𝟙 _,Category.id_comp _⟩⟩
  | succ q =>
    obtain ⟨s,t⟩ := (h (q+1+1)).some
    rw [classes_succ] at t
    let e := higherShift f M q
    refine ⟨⟨e.hom ≫ s,?_⟩⟩
    rw [← cancel_mono e.hom,Category.assoc,Category.assoc]
    change e.hom ≫ s ≫ classes f (Q M) (q+1) ≫ Projection.δ f M (q+1) = _
    rw [t,Category.comp_id,Category.id_comp]
end LeraySplitting
end Oka.Grauert.AnalyticSpace
