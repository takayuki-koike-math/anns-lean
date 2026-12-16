module

public import Oka.LerayComparison
public import Oka.DenseFrames
public import Oka.ComplexStalkExact

/-! Evaluation of a section in the residue fibre and its behaviour under passage to the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {V W : Opens Y} {p : Y} {M : SheafOfModules.{0} S}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)

def value (M : SheafOfModules.{0} S) (p : Y) :
    let _ := sectionsModule c M
    Sec M ⊤ →ₗ[ℂ] space D c M p :=
  let _ := sectionsModule c M
  (project D c M p).comp (globalMap c p M)

include hc

theorem local_product (hp : p ∈ V) (a : Coeff S V) (s : Sec M V) :
    project D c M p (germ c M hp (a • s)) =
      B.ev ⟨p,hp⟩ (D.map V a) • project D c M p (germ c M hp s) := by
  rw [← StalkModule.act_germ,project_act D c M p b hc,StalkRing.eval_germ]

theorem raw_value (hp : p ∈ V) {s : Sec M V} (hs : s ∈ D.raw M V) :
    project D c M p (germ c M hp s) = 0 := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a,ha,t,rfl⟩ := hs
    rw [local_product D c b hc,ha,map_zero,zero_smul]
  | zero => rw [at_zero,map_zero]
  | add x y _ _ hx hy => rw [at_add,map_add,hx,hy,add_zero]
  | smul a x _ hx => rw [local_product D c b hc,hx,smul_zero]

theorem value_equal (hp : p ∈ V) {s t : Sec M V} (hs : D.q M V s = D.q M V t) :
    project D c M p (germ c M hp s) = project D c M p (germ c M hp t) := by
  obtain ⟨W,i,hw,h⟩ := D.reduce_zero (s-t)
    (show D.q M V (s-t) = 0 by rw [map_sub,hs,sub_self]) p hp
  have e := raw_value D c b hc hw h
  rw [at_res] at e
  calc
    _ = project D c M p (germ c M hp ((s-t)+t)) := by rw [sub_add_cancel]
    _ = _ := by rw [at_add,map_add,e,zero_add]

theorem value_product (a : B.Global) (s t : Sec M ⊤)
    (e : D.q M ⊤ t = a • D.q M ⊤ s) (p : Y) :
    let _ := sectionsModule c M
    value D c M p t = B.val a p • value D c M p s := by
  let _ := sectionsModule c M
  obtain ⟨V,i,hv,z,hz⟩ := D.onto a p trivial
  change D.map V z = ρ B.R i a at hz
  have ht : D.q M V (rst M i t) = D.q M V (z • rst M i s) := by
    rw [D.q_smul,D.q_res,D.q_res,hz,e,rst_smul]
  have h := value_equal D c b hc hv ht
  rw [local_product D c b hc,at_res,at_res,hz,B.res] at h
  exact h
end Oka.Grauert.Leray
