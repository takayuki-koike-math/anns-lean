module

public import Oka.StalkNakayama
public import Oka.StalkGenerators

/-! The complex fibre of a coherent sheaf over an analytic local ring, including nonreduced bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


def powers (n : ℕ) : Submodule ℂ (G c M p) :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  (Tower.powPiece (maximal D p) (G c M p) n).restrictScalars ℂ

abbrev multiples := powers D c M p 1

abbrev space := G c M p ⧸ multiples D c M p

abbrev project : G c M p →ₗ[ℂ] space D c M p := (multiples D c M p).mkQ

def size : ℕ := Module.finrank ℂ (space D c M p)

theorem project_zero (x : G c M p) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    project D c M p x = 0 ↔ x ∈ maximal D p • (⊤ : Submodule (stalk S p) (G c M p)) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  dsimp only
  rw [← pow_one (maximal D p)]
  exact Submodule.Quotient.mk_eq_zero _

include hc

theorem evaluate (z : ℂ) : StalkRing.eval D p (StalkModule.constants c p z) = z := by
  change StalkRing.eval D p (StalkRing.germ S (show p ∈ (⊤ : Opens Y) from trivial) (c z)) = _
  rw [eval_germ,show D.map ⊤ (c z) = b.scalars z from DFunLike.congr_fun hc z]
  exact b.ev_scalars _ _

theorem project_act (z : stalk S p) (x : G c M p) :
    project D c M p (act z x) = StalkRing.eval D p z • project D c M p x := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  let t := StalkModule.constants c p (StalkRing.eval D p z)
  have ht : z - t ∈ maximal D p := by rw [mem_maximal,map_sub,evaluate D c p b hc,sub_self]
  rw [← map_smul,← constant_action,← sub_eq_zero,← map_sub]
  apply (project_zero D c M p _).mpr
  change z • x - t • x ∈ _
  rw [← sub_smul]
  exact Submodule.smul_mem_smul ht Submodule.mem_top

theorem project_combination (v : I → G c M p) (w : I → stalk S p) :
    (let _ := StalkRing.ring D p
     let _ := structureAt c M p
     project D c M p (Fintype.linearCombination (stalk S p) v w)) =
       Fintype.linearCombination ℂ (project D c M p ∘ v) (StalkRing.eval D p ∘ w) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  dsimp only
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => project_act D c M p b hc (w i) (v i)

end Oka.Grauert.LocalRank
