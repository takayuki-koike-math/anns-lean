module

public import Oka.CohomologyPullUnit

/-! Agreement with excision for closed supports, and linearity for the canonical scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologyPull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CategoryTheory.Abelian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F G : AbSheaf Y}
variable {C C' : ShortComplex (AbSheaf Y)} (h : C.ShortExact)
variable (q : ℕ)

set_option synthInstance.maxHeartbeats 170000
attribute [local instance] CompactTrace.left CompactTrace.right additive

theorem excision [T2Space X] (t : Topology.IsClosedEmbedding i) (s : Supported i F)
    (x : F.H q) : pull i F q x = cohomology t s q x :=
  (FiniteComparison.cohomology (ClosedSupport.finite t) _ q).injective
    ((pushed_pull i q (ClosedSupport.finite t) x).trans (ClosedSupport.compare t s q x).symm)

def linear {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
    (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    let _ := Serre.complexModule c M q
    let _ := ClosedSupport.complex i c M q
    (under M).H q →ₗ[ℂ] ClosedSupport.space i M q := by
  let _ := Serre.complexModule c M q
  let _ := ClosedSupport.complex i c M q
  exact { pull i (under M) q with
    map_smul' := fun a x => natural i q (Serre.mult M (c a)) x }

open CompactTrace in
theorem trace (Z : Set Y) (x : ASec F ⊤) :
    onSections (incl Z) F x = restrictTop Z F ⊤ (subset_univ _) x := by
  unfold restrictTop
  rw [AddMonoidHom.comp_apply]
  change _ = rr (inv Z F) (le_refl ⊤) (onSec Z F ⊤ x)
  rw [rr_id,onSec,unit_eq]
  rfl
end Oka.Grauert.CohomologyPull
