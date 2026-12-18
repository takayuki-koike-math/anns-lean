module

public import Oka.AnalyticSpaceLerayCokernel
public import Oka.AnalyticSpaceProjectionAdditive

/-! The first direct image of a composite when the first Godement boundary splits. -/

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

abbrev kernelRow : ShortComplex (SheafOfModules.{0} Y.R) :=
  ShortComplex.mk (kernel.ι (edge f M)) (edge f M) (kernel.condition _)

variable {f M} (s : SplitEpi (edge f M))

def split : (kernelRow f M).Splitting :=
  ShortComplex.Splitting.ofExactOfSection (kernelRow f M)
    (ShortComplex.exact_kernel (edge f M)) s.section_ s.id
    (inferInstanceAs (Mono (kernel.ι (edge f M))))

theorem composite_exact (f : X ⟶ Y) (k : Y ⟶ Z) (M : SheafOfModules.{0} X.R) :
    ExactPair ((direct k.lift.σ).map (row f M).g ≫
      (direct k.lift.σ).map (kernel.ι (edge f M))) (edge (f ≫ k) M) := by
  rw [← Functor.map_comp,row_g]
  exact boundary_exact (f ≫ k) (Godement.row_exact X.scalars M)

def first (s : SplitEpi (edge f M)) :
    (image (f ≫ k) 1).obj M ≅
      (image k 1).obj (push f.lift.σ M) ⊞ push k.lift.σ ((image f 1).obj M) := by
  let _ := boundary_epi k (row_exact f M) (flasque f M)
  let _ : Epi (edge (f ≫ k) M) :=
    boundary_epi (f ≫ k) (Godement.row_exact X.scalars M) (Godement.flasque X.scalars M)
  exact remainderIso ((split s).map (direct k.lift.σ))
    (boundary_exact k (row_exact f M)) (composite_exact f k M)

def next (s : SplitEpi (edge f M)) (q : ℕ) :
    (image k (q+1)).obj (push f.lift.σ (Q M)) ≅
      (image k (q+1+1)).obj (push f.lift.σ M) ⊞ (image k (q+1)).obj ((image f 1).obj M) := by
  let _ := Projection.image_additive k (q+1)
  exact ((split s).map (image k (q+1))).isoBinaryBiproduct ≪≫
    biprod.mapIso (shift k (row_exact f M) (flasque f M) q) (Iso.refl _)
end LeraySplitting
end Oka.Grauert.AnalyticSpace
