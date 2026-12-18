module

public import Oka.IdealTowerTransition

/-! Stalk test for the comparison map and the complement of the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable [T2Space Y]

theorem comparison_iff (b : Atlas B) (l : Local P) (h : Kills d (pulled u P) v)
    (t : (Parameter.image u M q).IsFiniteType) :
    Function.Bijective (morph c p (comparison u q c d b l h)) ↔
      At c P (higher u q v) p := by
  have e := (l.presents D c t).at_stalk c p
  exact ⟨e.comp c (comparison_comm u q c d b l h),
    fun k => e.bijective c k (comparison_comm u q c d b l h)⟩

theorem outside (b : Atlas B) (l : Local P)
    (h : Presents d (pulled u P) v)
    (t : (Parameter.image u M q).IsFiniteType)
    (off : p ∉ moduleSupport (Parameter.image u N q)) (e : p ∉ zeros P) :
    Function.Bijective (morph c p (comparison u q c d b l (h.kills d))) := by
  apply (comparison_iff u q c p d b l (h.kills d) t).mpr
  let _ := structureAt c (Parameter.image u M q) p
  have j : P p = ⊤ := not_ne_iff.mp e
  constructor
  · exact fun x => ⟨0,(map_zero _).trans (germ_zero c off x).symm⟩
  · intro x
    rw [part_top c _ j]
    exact ⟨fun _ => Submodule.mem_top,fun _ => germ_zero c off _⟩
end Oka.Grauert.IdealFamily
