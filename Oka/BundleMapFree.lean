module

public import Oka.BundleMapRows
public import Oka.ConstantRank
public import Oka.AnalyticSpaceReduction
public import Oka.GermFamilyGlue
public import Oka.AnalyticSpaceBaseModules

/-! Finite locally free modules, pullback, and the reduced-base rank criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}

structure FiniteLocallyFree (P : SheafOfModules.{0} Y.R) : Prop where
  coherent : Coherent Y.R P
  free : ∀ y, LocalRank.FreeAt Y.scalars P y

theorem FiniteLocallyFree.near (a : FiniteLocallyFree (Y := Y) P) (y : Y) :
    FreeNear P y (LocalRank.size Y.T Y.scalars P y) := by
  obtain ⟨n,t⟩ := (LocalRank.free_iff Y.T Y.scalars P y a.coherent).mp (a.free y)
  rw [LocalRank.size_of_near Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant) t]
  exact t

theorem FiniteLocallyFree.locally_constant (a : FiniteLocallyFree (Y := Y) P) :
    IsLocallyConstant (LocalRank.size Y.T Y.scalars P) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨U,u,t⟩ := a.near y
  filter_upwards [U.isOpen.mem_nhds u] with w b
  exact LocalRank.size_of_near Y.T Y.scalars _ w Y.atlas (RingHom.ext Y.reduce_constant) ⟨U,b,t⟩

theorem FiniteLocallyFree.pullback (a : FiniteLocallyFree (Y := Y) P) (k : Z ⟶ Y) :
    FiniteLocallyFree (Y := Z) ((pull k).obj P) := by
  refine ⟨coherent_pull k a.coherent,fun z => ?_⟩
  let _ := (k.stalkMap z).toAlgebra
  let _ : Module.Free (Y.LocalRing (k.base z)) (G Y.scalars P (k.base z)) := a.free _
  exact Module.Free.of_equiv (scalarExtension k z P)

theorem FiniteLocallyFree.left (s : C.ShortExact) (c : Coherent Y.R C.X₁)
    (b : FiniteLocallyFree (Y := Y) C.X₂) (a : FiniteLocallyFree (Y := Y) C.X₃) :
    FiniteLocallyFree (Y := Y) C.X₁ :=
  ⟨c,fun y => free_left s c.1 (b.free y) (a.free y)⟩

theorem reduced_sections (r : ∀ y : Y, IsReduced (Y.LocalRing y)) (V : Opens Y) :
    Function.Injective (Y.T.map V) := by
  intro s t e
  apply GermFamily.germ_ext
  intro y
  have a : Function.Injective (StalkRing.reduce Y.T y.val) := by
    let _ := r y.val
    rw [RingHom.injective_iff_ker_eq_bot,reduction_kernel,nilradical_eq_zero]
    rfl
  apply a
  rw [reduce_germ,reduce_germ,e]

theorem free_iff_constant (r : ∀ y : Y, IsReduced (Y.LocalRing y)) (m : Coherent Y.R P) :
    FiniteLocallyFree (Y := Y) P ↔ IsLocallyConstant (LocalRank.size Y.T Y.scalars P) := by
  refine ⟨fun a => a.locally_constant,fun a => ⟨m,fun y => ?_⟩⟩
  exact LocalRank.free_of_near _ _ _ ((LocalRank.constant_iff Y.T Y.scalars P y Y.atlas
    (RingHom.ext Y.reduce_constant) (reduced_sections r) m.1 _).mp
      ((IsLocallyConstant.iff_eventually_eq _).mp a y))
end Oka.Grauert.AnalyticSpace.BundleMap
