module

public import Oka.RestrictionClosed

/-! The essential image of a closed subspace consists precisely of modules with zero exterior stalks annihilated along the subspace by its vanishing ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (M)
def Supported (E : Set Y) : Prop :=
  (∀ y ∉ E, ∀ x : ComplexStalk.G c M y, x = 0) ∧
    ∀ p : E, let _ := structureAt c M p.val
      along D E p.val • (⊤ : Submodule (stalk S p.val) (ComplexStalk.G c M p.val)) = ⊥

theorem mono (t : Supported D c M E) : Mono (unit D c M E) := by
  have l (U : Opens Y) : Function.Injective (action (unit D c M E) U) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    apply FormalLifts.vanishes c
    intro y hy
    by_cases k : y ∈ E
    · have e : ComplexStalk.morph c y (unit D c M E) (ComplexStalk.germ c M hy x) = 0 := by
        rw [ComplexStalk.morph_germ,h,ComplexStalk.at_zero]
      let _ := structureAt c M y
      exact (Submodule.eq_bot_iff _).mp (t.2 ⟨y,k⟩) _
        ((unit_zero_iff D c M (⟨y,k⟩ : E) _).mp e)
    · exact t.1 y k _
  constructor
  intro L a b e
  ext P x
  apply l
  exact congrArg (fun w : L ⟶ push (map D E) (sheaf D c M E) => action w P.unop x) e

variable (h : IsClosed E)
include h
theorem unit_iso_iff : IsIso (unit D c M E) ↔ Supported D c M E := by
  constructor
  · intro i
    have z (y : Y) := ComplexStalk.injective c (unit D c M E) y
    constructor
    · intro y hy x
      exact z y ((outside D c h _ y hy _).trans (map_zero _).symm)
    · intro p
      let _ := structureAt c M p.val
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      exact z p.val (((unit_zero_iff D c M p x).mpr hx).trans (map_zero _).symm)
  · intro t
    have := mono D c M t
    have := epi_unit D c h M
    exact isIso_of_mono_of_epi _

theorem image_iff :
    (direct (map D E)).essImage M ↔ Supported D c M E := by
  rw [← unit_iso_iff D c M h,← unit_eq]
  let _ := (fullyFaithful D c E).full
  let _ := (fullyFaithful D c E).faithful
  constructor
  · rintro ⟨K,⟨e⟩⟩
    exact (adjunction D c E).isIso_unit_app_of_iso e.symm
  · intro k
    exact ⟨(pullback D c E).obj M,⟨(asIso ((adjunction D c E).unit.app M)).symm⟩⟩
end Oka.Grauert.Restriction
