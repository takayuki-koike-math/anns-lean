module

public import Oka.ProjectiveFamilyStructure
public import Oka.ProjectiveFamilyJump

/-! The first direct image is killed by a single power of the parameter, with the stated stalk dimension. -/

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


theorem killed (q : ℕ) :
    Parameter.times (unthick B) (directImage b D (q+1)) (plane.parameter b) = 0 := by
  rw [directImage,← Parameter.derived_times]
  let F := (direct family.σ).rightDerived (q+1)
  change F.map (operator b D b) = 0
  rw [← inc_into,Functor.map_comp,
    (structure_zero q).eq_of_tgt (F.map (inc b D)) 0,Limits.zero_comp]

theorem stalk_killed (q : ℕ) : mult plane (directImage b D (q+1)) b = 0 := by
  unfold mult ComplexStalk.scale
  rw [killed]
  ext x
  obtain ⟨V,_,hv,t,rfl⟩ := ComplexStalk.repr x (show b ∈ (⊤ : Opens Base) from trivial)
  rw [ComplexStalk.morph_germ]
  exact ComplexStalk.at_zero plane.atlas.scalars hv

theorem multiplicity (hd : D.Finite) (he : D.Nonempty) :
    Module.finrank ℂ (ComplexStalk.G plane.atlas.scalars (directImage b D 1) b) = D.ncard - 1 := by
  have h := jump_size b D hd he b
  rw [ite_eq_left rfl,defect,stalk_killed b D 0,LinearMap.ker_zero] at h
  exact (finrank_top ℂ _).symm.trans h

theorem rank_higher (hd : D.Finite) (he : D.Nonempty) (p : Base) :
    genericNumber plane family (J b D) 1 p = 0 := by
  have h := jump_formula plane family (J b D) 1 totalAtlas (regular_J b D)
    (supported_J b D) (coherent_J b D hd) p
  have e : H b D 1 p = excess plane family (J b D) 1 p :=
    (H_one b D hd he p).trans (jump_size b D hd he p).symm
  change numbers plane family (J b D) 1 p = _ at e
  omega

theorem correction_one (hd : D.Finite) (he : D.Nonempty) (p : Base) (m : ℕ) :
    correction plane family (J b D) 1 p (m+1) = if p = b then D.ncard - 1 else 0 := by
  by_cases hp : p = b
  · subst p
    have h := jump_size b D hd he b
    change powerDefect plane (directImage b D 1) b (m+1) = _
    unfold powerDefect
    rw [stalk_killed b D 0,zero_pow (by omega : m+1 ≠ 0)]
    rw [defect,stalk_killed b D 0] at h
    exact h
  rw [ite_eq_right hp]
  apply correction_zero plane _ _ _ _ (Curve.coherent plane family (J b D) 1 totalAtlas
    (supported_J b D) (coherent_J b D hd))
  exact (jump_size b D hd he p).trans (ite_eq_right hp)

end Oka.Grauert.ProjectiveFamily
