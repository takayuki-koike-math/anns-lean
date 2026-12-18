module

public import Oka.FibreCohomologyBundle

/-! The ranks of the three sheaves equal the nullity, rank and corank of the actual fibre cohomology map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
variable (a : Adapted f u k) (s : IsPullback j g f k)
include h m l n a s

theorem Adapted.ranks (q : ℕ) (z : Z)
    (t : BundleMap.ConstantRank (Y := Z) ((image g q).map ((pull j).map u))) :
    fibreRank (kernel ((image g q).map ((pull j).map u))) z = nullities f u (k.base z) q ∧
    fibreRank (Abelian.image ((image g q).map ((pull j).map u))) z = images f u (k.base z) q ∧
    fibreRank (cokernel ((image g q).map ((pull j).map u))) z = cokernels f u (k.base z) q := by
  have e := a.corank h m l n s q z
  have u₁ : fibreRank ((image g q).obj ((pull j).obj M)) z = dimension f M q (k.base z) :=
    (Generic.rank (proper_module s h) (coherent_pull j m)
      (Generic.OnBase.square h m a.source s z) q).symm.trans (TopDegree.dimension_pull h s q z)
  have u₂ : fibreRank ((image g q).obj ((pull j).obj N)) z = dimension f N q (k.base z) :=
    (Generic.rank (proper_module s l) (coherent_pull j n)
      (Generic.OnBase.square l n a.target s z) q).symm.trans (TopDegree.dimension_pull l s q z)
  have b := (t.rank_corank z).symm.trans (u₂.trans (balance u l n _ q).symm)
  rw [e,add_comm (cokernels _ _ _ _)] at b
  have c := Nat.add_right_cancel b
  have r := (t.rank_nullity z).symm.trans (u₁.trans (nullity u h m _ q).symm)
  rw [c,add_comm (images _ _ _ _)] at r
  exact ⟨Nat.add_right_cancel r,c,e⟩

omit s in
theorem Adapted.restrict (i : D ⟶ Z) : Adapted f u (i ≫ k) := by
  refine ⟨Generic.OnBase.restrict h m i (fun _ => a.source _),
    Generic.OnBase.restrict l n i (fun _ => a.target _),?_⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  exact (i.base.hom.continuous.tendsto p).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp a.locally_constant _)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
