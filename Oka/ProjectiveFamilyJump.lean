module

public import Oka.ProjectiveFamilyNumbers

/-! The obstruction space at b has the prescribed dimension, with all higher comparisons isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


theorem rank_zero (hd : D.Finite) (p : Base) :
    genericNumber plane family (J b D) 0 p = 1 := by
  let _ : PreconnectedSpace Base := isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
  have h := coherent_J b D hd
  obtain ⟨V,hv,hV⟩ := punctured_excess plane family (J b D) totalAtlas (supported_J b D) h b
  obtain ⟨y,hy,hn⟩ := plane.other hv
  have e := jump_formula plane family (J b D) 0 totalAtlas (regular_J b D) (supported_J b D) h y
  rw [hV y hy hn,hV y hy hn,add_zero,add_zero] at e
  exact (generic_constant plane family (J b D) 0 totalAtlas (supported_J b D) h p y).trans
    (e.symm.trans (ordinary_zero b D hn))

theorem free_direct (hd : D.Finite) (p : Base) : FreeNear (directImage b D 0) p 1 := by
  rw [← rank_zero b D hd p]
  exact free_zero plane family (J b D) totalAtlas (regular_J b D)
    (supported_J b D) (coherent_J b D hd) p

theorem jump_size (hd : D.Finite) (he : D.Nonempty) (p : Base) :
    defect plane (directImage b D 1) p = if p = b then D.ncard - 1 else 0 := by
  have e := jump_formula plane family (J b D) 0 totalAtlas (regular_J b D)
    (supported_J b D) (coherent_J b D hd) p
  rw [excess_zero plane family (J b D) (regular_J b D),
    rank_zero b D hd,add_zero] at e
  change H b D 0 p = 1 + defect plane (directImage b D 1) p at e
  rw [H_zero b D hd he] at e
  split <;> split at e <;> first | contradiction | omega

theorem base_change_zero (hd : D.Finite) (he : D.Nonempty) (p : Base) :
    FibreComparison plane family (J b D) 0 totalAtlas p ↔ p ≠ b ∨ D.ncard ≤ 1 := by
  rw [comparison_equiv plane family (J b D) 0 totalAtlas (regular_J b D),
    ← excess_iff plane family (J b D) 0 totalAtlas (regular_J b D)
      (supported_J b D) (coherent_J b D hd)]
  change defect plane (directImage b D 1) p = 0 ↔ _
  rw [jump_size b D hd he]
  split <;> simp_all only [Nat.sub_eq_zero_iff_le,ne_eq,not_true_eq_false,
    not_false_eq_true,true_or,false_or]

theorem base_change_higher (hd : D.Finite) (q : ℕ) (p : Base) :
    FibreComparison plane family (J b D) (q+1) totalAtlas p := by
  apply (actual_comparison plane family (J b D) (q+1) totalAtlas
    (regular_J b D) (supported_J b D) (coherent_J b D hd) p).mpr
  refine ⟨0,zero_free (V := ⊤) ?_ trivial⟩
  intro W _ t
  exact congrArg (fun α => action α W t) ((IsZero.iff_id_eq_zero _).mp (zero_higher b D hd q))

end Oka.Grauert.ProjectiveFamily
