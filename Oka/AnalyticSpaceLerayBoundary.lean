module

public import Oka.AnalyticSpaceProjectionInduction

/-! Degree-zero and positive connecting morphisms of a row with flasque middle term. -/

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

variable {C : ShortComplex (SheafOfModules.{0} X.R)}
variable (h : C.ShortExact)

def boundary : push f.lift.σ C.X₃ ⟶ (image f 1).obj C.X₁ :=
  (Grauert.zeroth f.lift.σ C.X₃).inv ≫ (longExact (direct f.lift.σ) h).connecting 0

theorem boundary_exact : ExactPair ((direct f.lift.σ).map C.g) (boundary f h) :=
  exact_pair_of_iso ((longExact (direct f.lift.σ) h).last 0).exact
    (Grauert.zeroth f.lift.σ C.X₂).symm (Grauert.zeroth f.lift.σ C.X₃).symm (Iso.refl _)
    (Canonical.zeroth_natural C.g f.lift.σ).symm (Category.comp_id _)

include h in
theorem initial_exact : ExactPair ((direct f.lift.σ).map C.f) ((direct f.lift.σ).map C.g) :=
  exact_pair_of_iso ((longExact (direct f.lift.σ) h).middle 0).exact
    (Grauert.zeroth f.lift.σ C.X₁).symm (Grauert.zeroth f.lift.σ C.X₂).symm
    (Grauert.zeroth f.lift.σ C.X₃).symm
    (Canonical.zeroth_natural C.f f.lift.σ).symm (Canonical.zeroth_natural C.g f.lift.σ).symm

variable (a : TopCat.Sheaf.IsFlasque (under C.X₂))
include a

theorem connecting_epi (q : ℕ) : Epi ((longExact (direct f.lift.σ) h).connecting q) :=
  ((longExact (direct f.lift.σ) h).first q).exact.epi_f
    ((Godement.acyclic f.lift.σ _ a q).eq_of_tgt _ _)

theorem boundary_epi : Epi (boundary f h) :=
  let _ := connecting_epi f h a 0
  inferInstanceAs (Epi ((Grauert.zeroth f.lift.σ C.X₃).inv ≫
    (longExact (direct f.lift.σ) h).connecting 0))

theorem connecting_iso (q : ℕ) : IsIso ((longExact (direct f.lift.σ) h).connecting (q+1)) := by
  let _ := connecting_epi f h a (q+1)
  let _ := ((longExact (direct f.lift.σ) h).last (q+1)).exact.mono_g
    ((Godement.acyclic f.lift.σ _ a q).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

def shift (q : ℕ) :
    (image f (q+1)).obj C.X₃ ≅ (image f (q+1+1)).obj C.X₁ :=
  let _ := connecting_iso f h a q
  asIso ((longExact (direct f.lift.σ) h).connecting (q+1))
end LeraySplitting
end Oka.Grauert.AnalyticSpace
