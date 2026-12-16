module

public import Oka.ClosedSupportCohomology
public import Oka.InverseImageAdditive
public import Oka.CohomologyFunctorScalars
public import Oka.ModuleSupport

/-! Excision to a closed subspace is complex linear for the scalar action on its inverse-image sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
variable {L N : AbSheaf Y} {U V W : Opens Y} {D P Q : Opens X}
variable (h : Topology.IsClosedEmbedding f)
open Serre
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N' : SheafOfModules.{0} R}


theorem supported (hs : moduleSupport M ⊆ range f) : Supported f (under M) := by
  intro W hw t
  have i : W ≤ offSupport M := by
    intro y hy e
    obtain ⟨x,rfl⟩ := hs e
    exact hw x hy
  exact zero_off M i t

abbrev space (f : TopCat.of X ⟶ TopCat.of Y) (M : SheafOfModules.{0} R) (q : ℕ) :=
  ((inverseImage f).obj (under M)).H q

abbrev complex (f : TopCat.of X ⟶ TopCat.of Y) (c : ℂ →+* Coeff R ⊤)
    (M : SheafOfModules.{0} R) (q : ℕ) : Module ℂ (space f M q) :=
  scalars (inverseImage f) M q c

variable [T2Space X]

def linear (h : Topology.IsClosedEmbedding f) (c : ℂ →+* Coeff R ⊤)
    (hs : moduleSupport M ⊆ range f) (q : ℕ) :
    let _ := complexModule c M q
    let _ := complex f c M q
    (under M).H q ≃ₗ[ℂ] space f M q := by
  let _ := complexModule c M q
  let _ := complex f c M q
  exact { cohomology h (supported hs) q with
    map_smul' := fun a x => natural h (supported hs) (supported hs) (mult M (c a)) q x }

end Oka.Grauert.ClosedSupport
