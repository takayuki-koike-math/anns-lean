module

public import Oka.RelativeFlatnessReducedPatch
public import Oka.AnalyticSpaceTargetOpen

/-! Generic flatness on a reduced complex analytic base. Density needs no properness. Proper support makes the exceptional set analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension Locality OpenPart
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {r : ℕ} {s : Fin r → Y.A.Global}

theorem bad_over (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (D : Opens Y) :
    badBase (OpenPart.over f D) (Open.restrict (pre f.base D) M) =
      (OpenPart.inclusion D).base ⁻¹' badBase f M :=
  Set.ext fun y => not_congr (over_along f M D y)

theorem dense_flat (f : X ⟶ Y) (m : Coherent X.R M)
    (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    Dense (badBase f M)ᶜ := by
  rw [dense_iff_inter_open]
  intro U o k
  obtain ⟨p,l,z⟩ := (Normalize.dense_reg Y.atlas).inter_open_nonempty U o k
  obtain ⟨D,t,e,r,⟨c⟩⟩ := Normalize.patch_inside (U := ⟨U,o⟩) z l
  have a := patch_dense (OpenPart.over f D) (Open.coherent _ m) c (open_reduced h D)
  rw [bad_over] at a
  let _ : Nonempty (OpenPart.space D).carrier := ⟨(⟨p,t⟩ : D)⟩
  obtain ⟨y,b⟩ := a.nonempty
  exact ⟨y.val,e y.property,b⟩

theorem generic (m : Coherent X.R M) (p : ProperSupport f.base M)
    (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    AnalyticSubset Y.A (badBase f M) ∧ Dense (badBase f M)ᶜ ∧
      ∀ y ∉ badBase f M, ∀ᶠ z in 𝓝 y, FlatAlong f.lift M z X.scalars := by
  refine ⟨bad_analytic p m,dense_flat f m h,fun y l => ?_⟩
  exact along_near p m (of_not_not l)

theorem dense_along (f : X ⟶ Y) (m : Coherent X.R M)
    (h : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    Dense {y | FlatAlong f.lift M y X.scalars} :=
  (dense_flat f m h).mono fun _ z => of_not_not z

theorem generic_reduced {A : Type} [TopologicalSpace A] [T2Space A]
    [LocallyCompactSpace A] [SecondCountableTopology A] {B : Functions A}
    {b : Atlas B} {g : X ⟶ ofReduced b} (m : Coherent X.R M)
    (p : ProperSupport g.base M) :
    AnalyticSubset B (badBase g M) ∧ Dense (badBase g M)ᶜ ∧
      ∀ y ∉ badBase g M, ∀ᶠ z in 𝓝 y, FlatAlong g.lift M z X.scalars :=
  generic m p (fun y => Normalize.reduced_stalk B y)
end Oka.Grauert.AnalyticSpace.RelativeFlatness
