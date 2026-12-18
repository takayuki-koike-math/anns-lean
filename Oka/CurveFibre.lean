module

public import Oka.CurveDivision
public import Oka.CurveElimination
public import Oka.StalkBaseDimension

/-! Evaluating local generators in the fibre of a module, defined as the stalk modulo the coordinate parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound


abbrev Fibre (M : SheafOfModules.{0} B.R) (p : Y) :=
  Reduction (unthick B) c.atlas.scalars M p (c.parameter p)

abbrev size (M : SheafOfModules.{0} B.R) (p : Y) := Module.finrank ℂ (Fibre c M p)

abbrev quotientMap (M : SheafOfModules.{0} B.R) (p : Y) :=
  (scale (unthick B) c.atlas.scalars M p (c.parameter p)).range.mkQ

abbrev point (M : SheafOfModules.{0} B.R) (hp : p ∈ U) (x : Sec M U) : Fibre c M p :=
  quotientMap c M p (germ c.atlas.scalars M hp x)

theorem point_rst (i : V ≤ U) (hv : p ∈ V) (x : Sec M U) :
    point c M hv (rst M i x) = point c M (i hv) x := by
  rw [point,at_res]

theorem point_smul (hp : p ∈ U) (a : Coeff B.R U) (x : Sec M U) :
    point c M hp (a • x) = B.ev ⟨p,hp⟩ a • point c M hp x := by
  obtain ⟨W,i,hw,d,hd⟩ := c.divide hp a
  let b := B.ev ⟨p,hp⟩ a
  have he : ρ B.R i a = ρ B.R le_top (c.atlas.scalars b) + ρ B.R le_top (c.parameter p) * d :=
    (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  rw [← point_rst c i hw,← point_rst c i hw x,rst_smul,he,add_smul,mul_smul]
  unfold point
  rw [at_add,at_scale,map_add,map_smul]
  have hz : quotientMap c M p
      (germ c.atlas.scalars M hw (ρ B.R (le_top (a := W)) (c.parameter p) •
        (d • rst M i x))) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨germ c.atlas.scalars M hw (d • rst M i x),scale_germ _ _ _ _ _⟩
  rw [hz,add_zero]

variable [Fintype I] {s : I → Sec N U}

def fromRows (s : I → Sec N U) (hp : p ∈ U) : (I → ℂ) →ₗ[ℂ] Fibre c N p where
  toFun a := ∑ j, a j • point c N hp (s j)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,Finset.smul_sum,RingHom.id_apply,smul_assoc]

theorem point_combine (i : V ≤ U) (hv : p ∈ V) (a : Row B.R I V) :
    point c N hv (combine s i a) = fromRows c s (i hv) (fun j => B.ev ⟨p,hv⟩ (a j)) := by
  rw [point,combine,at_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (point_smul c hv (a j) (rst N i (s j))).trans
    (congrArg (_ • ·) (point_rst c i hv (s j)))

theorem onto (hp : p ∈ U) (h : Spans s p) :
    Function.Surjective (fromRows c s hp) := by
  intro x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨V,i,hv,t,rfl⟩ := repr y hp
  obtain ⟨W,j,hw,a,ha⟩ := h i hv t
  exact ⟨_,(point_combine c (s := s) (j.trans i) hw a).symm.trans
    ((congrArg (point c N hw) ha).trans (point_rst c j hw t))⟩

end Oka.Grauert.Curve
