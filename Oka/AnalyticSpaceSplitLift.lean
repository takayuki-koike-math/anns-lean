module

public import Oka.AnalyticSpaceSplitMap
public import Oka.SplitExtensionTest

/-! Morphisms to a split space over a given base map correspond to linear maps with square-zero image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {M M' : SheafOfModules.{0} X.R} {N N' : SheafOfModules.{0} Y.R}
variable (m : Coherent X.R M) (m' : Coherent X.R M') (n : Coherent Y.R N) (n' : Coherent Y.R N')
variable (f : X ⟶ Y) (a : N ⟶ push f.lift.σ (SheafOfModules.unit X.R))
variable {U V : Opens Y}

variable (z : Vanishes f.lift a)

def lift (n : Coherent Y.R N) (f : X ⟶ Y)
    (a : N ⟶ push f.lift.σ (SheafOfModules.unit X.R)) (z : Vanishes f.lift a) :
    X ⟶ space n :=
  ⟨f.base,f.hol,combineLift f.lift a z n.1,(preserves_iff _).mpr fun w =>
    (combine_incl f.lift a z (Y.scalars w)).trans (f.constants w)⟩

theorem lift_proj : lift n f a z ≫ proj n = f := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (combine_incl f.lift a z s).trans (ρ_id (pull f.lift.σ U s)).symm

theorem lift_nil (s : Sec N U) :
    pull (lift n f a z).lift.σ U (nil Y.T N U s) = component f.lift a U s :=
  combine_nil f.lift a z s

theorem lift_injective {c : N ⟶ push f.lift.σ (SheafOfModules.unit X.R)}
    {h : Vanishes f.lift c} (e : lift n f a z = lift n f c h) : a = c := by
  ext P s
  change component f.lift a P.unop s = component f.lift c P.unop s
  have d := pull_of_eq e P.unop (show pre f.base P.unop ≤ pre f.base P.unop from le_rfl)
    (nil Y.T N P.unop s)
  exact (lift_nil n f a z s).symm.trans (d.trans
    ((ρ_id (pull (lift n f c h).lift.σ P.unop (nil Y.T N P.unop s))).trans (lift_nil n f c h s)))

variable (r : X ⟶ space n)

def part (r : X ⟶ space n) :
    N ⟶ push (r ≫ proj n).lift.σ (SheafOfModules.unit X.R) where
  val := {
    app U := ModuleCat.ofHom (X := N.val.obj U)
      (Y := (push (r ≫ proj n).lift.σ (SheafOfModules.unit X.R)).val.obj U)
      { toFun := fun s => pull r.lift.σ U.unop (nil Y.T N U.unop s)
        map_add' := by intro s t; rw [map_add,map_add]
        map_smul' := by
          intro b s
          change pull r.lift.σ U.unop (nil Y.T N U.unop (b • s)) = _
          rw [← scale]
          exact map_mul (pull r.lift.σ U.unop) _ _ }
    naturality := by
      intro P Q i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change pull r.lift.σ Q.unop (nil Y.T N Q.unop (rst N i.unop.le s)) =
        ρ X.R (pre_le r.base i.unop.le) (pull r.lift.σ P.unop (nil Y.T N P.unop s))
      rw [← cut_nil Y.T N i.unop.le,pull_res r.lift.σ i.unop.le]
      rfl }

theorem part_vanishes : Vanishes (r ≫ proj n).lift (part n r) := by
  intro U s t
  change pull r.lift.σ U (nil Y.T N U s) * pull r.lift.σ U (nil Y.T N U t) = _
  rw [← map_mul]
  exact (congrArg (pull r.lift.σ U)
    (Pair.square (nil Y.T N U s) (nil Y.T N U t) rfl rfl)).trans (map_zero _)

theorem exists_lift (e : r ≫ proj n = f) :
    ∃ (t : N ⟶ push f.lift.σ (SheafOfModules.unit X.R)) (h : Vanishes f.lift t),
      lift n f t h = r := by
  subst f
  refine ⟨part n r,part_vanishes n r,Hom.section_ext (fun _ => rfl) ?_⟩
  intro U i s
  let v : Pair Y.T N U := s
  refine Eq.trans ?_ (ρ_id (pull r.lift.σ U s)).symm
  exact (map_add (pull r.lift.σ U) (incl Y.T N U v.fst) (nil Y.T N U v.snd)).symm.trans
    (congrArg (pull r.lift.σ U) (parts Y.T N v))
end Split
end Oka.Grauert.AnalyticSpace
