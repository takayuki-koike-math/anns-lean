module

public import Oka.IdealClassesExcision
public import Oka.IdealLocalTheorem
public import Oka.RestrictionClosed

/-! The canonical map to the pushforward of the restriction presents the quotient by the vanishing ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

variable {L : SheafOfModules.{0} S} {v : M ⟶ N} {w : M ⟶ L}
variable (l : Local P) (hM : M.IsFiniteType) (h : Presents c P v) (k : Presents c P w)

def identify : N ≅ L :=
  (h.iso c D l hM).symm ≪≫ k.iso c D l hM

@[reassoc]
theorem identify_comm : v ≫ (identify D c l hM h k).hom = w := by
  have e : proj c P M ≫ (h.iso c D l hM).hom = v := commutes c v (h.kills c)
  change v ≫ (h.iso c D l hM).inv ≫ (k.iso c D l hM).hom = w
  exact (congrArg (fun t => t ≫ (h.iso c D l hM).inv ≫ (k.iso c D l hM).hom) e.symm).trans
    (by rw [Category.assoc,Iso.hom_inv_id_assoc]; exact commutes c w (k.kills c))

theorem unit_presents (M : SheafOfModules.{0} S) (e : IsClosed E) :
    Presents c (Components.along D E) (Restriction.unit D c M E) := by
  refine ⟨Restriction.epi_unit D c e M,fun y x => ?_⟩
  let _ := structureAt c M y
  by_cases hy : y ∈ E
  · exact Restriction.unit_zero_iff D c M (⟨y,hy⟩ : E) x
  · rw [part_top c M (Restriction.exterior D e y hy)]
    exact ⟨fun _ => Submodule.mem_top,fun _ => Restriction.outside D c e _ y hy _⟩
end Oka.Grauert.IdealFamily

