module

public import Oka.CohomologyPullZero
public import Oka.CohomologyPullFinite

/-! For a closed map with finite fibres, pushforward identifies inverse-image restriction with the map induced by the adjunction unit. -/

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

def toPush (C : ShortComplex (AbSheaf Y)) :
    C ⟶ (C.map (inverseImage i)).map (directAb i) :=
  ShortComplex.homMk ((adjunction i).unit.app C.X₁) ((adjunction i).unit.app C.X₂)
    ((adjunction i).unit.app C.X₃) ((adjunction i).unit.naturality C.f).symm
    ((adjunction i).unit.naturality C.g).symm

variable [T2Space X] (k : FiniteOver i)

theorem unit_delta (x : C.X₃.H q) :
    Sheaf.H.δ (directAb_exact k (CohomologyPull.exact i h)) q (q+1) rfl
      (Sheaf.H.map ((adjunction i).unit.app C.X₃) q x) =
      Sheaf.H.map ((adjunction i).unit.app C.X₁) (q+1) (Sheaf.H.δ h q (q+1) rfl x) :=
  Sheaf.H.δ_naturality _ _ rfl h (directAb_exact k (CohomologyPull.exact i h)) (toPush i C) x

theorem pushed_pull (x : F.H q) :
    FiniteComparison.cohomology k _ q (pull i F q x) =
      Sheaf.H.map ((adjunction i).unit.app F) q x := by
  induction q generalizing F with
  | zero =>
    apply (sections _).injective
    refine (congrArg (sections _) (show FiniteComparison.cohomology k _ 0
      (pull i F 0 x) = (sections ((directAb i).obj ((inverseImage i).obj F))).symm
        (sections ((inverseImage i).obj F) (pull i F 0 x)) from rfl)).trans ?_
    rw [AddEquiv.apply_symm_apply,zero i x]
    exact (sections_natural ((adjunction i).unit.app F) x).symm
  | succ q ih =>
    obtain ⟨x,rfl⟩ := step_delta F q x
    rw [delta i (step_exact F) q x]
    refine (finite_delta (CohomologyPull.exact i (step_exact F)) k q _).trans ?_
    refine Eq.trans ?_ (unit_delta i (step_exact F) q k x)
    exact congrArg (Sheaf.H.δ _ q (q+1) rfl) (ih x)
end Oka.Grauert.CohomologyPull
