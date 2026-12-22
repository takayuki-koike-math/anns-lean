module

public import Oka.AnalyticSpaceOpenSpace
public import Oka.AnalyticSpaceValues

/-! # III.2.166. Pulling a section of a local model back to a smaller open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]

/-- Scalars obtained from an ambient space on any smaller open of the source. -/
abbrev read (f : OpenPart.space V ⟶ Y) (D : Opens Y)
    (i : U ≤ Open.up V (pre f.base D)) : Coeff Y.R D →+* Coeff X.R U :=
  (ρ X.R i).comp (pull f.lift.σ D)

theorem read_restrict (f : OpenPart.space V ⟶ Y) (D : Opens Y)
    (i : U ≤ Open.up V (pre f.base D)) (k : W ≤ U) (a : Coeff Y.R D) :
    ρ X.R k (read f D i a) = read f D (k.trans i) a :=
  Transfer.rr k i _

theorem read_const (f : OpenPart.space V ⟶ Y) (D : Opens Y)
    (i : U ≤ Open.up V (pre f.base D)) (z : ℂ) :
    read f D i (ρ Y.R le_top (Y.scalars z)) = ρ X.R le_top (X.scalars z) := by
  change ρ X.R i (pull f.lift.σ D (ρ Y.R le_top (Y.scalars z))) = _
  rw [← pull_res,f.constants]
  change ρ X.R i (ρ X.R (Open.up_mono V le_top)
    (ρ X.R (le_top (a := Open.up V ⊤)) (X.scalars z))) = _
  rw [Transfer.rr, Transfer.rr]

abbrev enter (k : W ≤ V) : OpenPart.space W ⟶ OpenPart.space V :=
  OpenPart.lift V (OpenPart.inclusion W) (fun x ↦ k x.property)

theorem enter_base (k : W ≤ V) (x : W) : (enter k).base x = (⟨x.val,k x.property⟩ : V) :=
  OpenPart.lift_base _ _ _ _

theorem enter_pull (k : W ≤ V) {B : Opens V} (i : W ≤ Open.up V B)
    (u : W ≤ Open.up W (pre (enter k).base B)) (s : Coeff X.R (Open.up V B)) :
    read (enter k) B u s = ρ X.R i s := by
  let D := Open.up V B
  have j : B ≤ pre (OpenPart.inclusion V).base D :=
    fun x hx => (Open.up_mem V x).mpr hx
  have eq : ρ (OpenPart.space V).R j (pull (OpenPart.inclusion V).lift.σ D s) = s :=
    (Transfer.rr (Open.up_mono V j) (Open.cut V D) s).trans (ρ_id _)
  have l : pre (enter k ≫ OpenPart.inclusion V).base D ≤ pre (OpenPart.inclusion W).base D :=
    fun x hx ↦ by
      change ((enter k).base x : V).val ∈ D at hx
      rw [enter_base] at hx
      exact hx
  have e := pull_of_eq (show enter k ≫ OpenPart.inclusion V = OpenPart.inclusion W from
    OpenPart.lift_comp _ _ _) D l s
  have v : pre (enter k).base B ≤ pre (enter k ≫ OpenPart.inclusion V).base D :=
    fun x hx => j hx
  have g : pull (enter k).lift.σ B s =
      ρ (OpenPart.space W).R v (pull (enter k ≫ OpenPart.inclusion V).lift.σ D s) :=
    (congrArg (pull (enter k).lift.σ B) eq.symm).trans (pull_res (enter k).lift.σ j _).symm
  change ρ X.R u (pull (enter k).lift.σ B s) = _
  rw [g,e]
  change ρ X.R u (ρ X.R (Open.up_mono W v) (ρ X.R (Open.up_mono W l)
    (ρ X.R (Open.cut W D) s))) = _
  rw [Transfer.rr, Transfer.rr]
  exact Transfer.rr ((u.trans (Open.up_mono W v)).trans (Open.up_mono W l)) (Open.cut W D) s

theorem enter_inside (k : W ≤ V) {B : Opens V} (i : W ≤ Open.up V B) :
    W ≤ Open.up W (pre (enter k).base B) := by
  intro x hx
  apply (Open.up_mem W ⟨x,hx⟩).mpr
  change (enter k).base _ ∈ B
  rw [enter_base]
  exact (Open.up_mem V ⟨x,k hx⟩).mp (i hx)

/-- Eliminate an intermediate coordinate change, even when its source is nonreduced. -/
theorem compose_read (f : OpenPart.space U ⟶ Y) (g : Y ⟶ Z) (r : OpenPart.space U ⟶ Z)
    (eq : f ≫ g = r) {D : Opens Z} {P : Opens Y}
    (j : P ≤ pre g.base D) (i : U ≤ Open.up U (pre f.base P))
    (l : U ≤ Open.up U (pre r.base D)) (a : Coeff Z.R D) :
    read f P i (ρ Y.R j (pull g.lift.σ D a)) = read r D l a := by
  have m : pre f.base P ≤ pre (f ≫ g).base D := fun _ hx ↦ j hx
  have e : pre (f ≫ g).base D ≤ pre r.base D := by rw [eq]
  have h : pull f.lift.σ P (ρ Y.R j (pull g.lift.σ D a)) =
      ρ (OpenPart.space U).R m (pull (f ≫ g).lift.σ D a) :=
    (pull_res f.lift.σ j _).symm
  change ρ X.R i (pull f.lift.σ P _) = _
  rw [h,pull_of_eq eq D e a]
  change ρ X.R i (ρ X.R (Open.up_mono U m) (ρ X.R (Open.up_mono U e)
    (pull r.lift.σ D a))) = _
  rw [Transfer.rr]
  exact Transfer.rr (i.trans (Open.up_mono U m)) (Open.up_mono U e) _

end ANNS.ChapterIII.SectionTopology


