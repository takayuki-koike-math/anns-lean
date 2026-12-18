module

public import Oka.SteinFactorSpace

/-! The fibre of the finite part is the set of connected components of the original fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

open FibrePairs SteinFactor

def componentsCongr {S D : Set Y} (e : S = D) :
    ConnectedComponents S ≃ ConnectedComponents D := by
  subst D
  exact Equiv.refl _

theorem componentsCongr_mk {S D : Set Y} (e : S = D) (y : S) :
    componentsCongr e (ConnectedComponents.mk y) =
      ConnectedComponents.mk (⟨y.val,show y.val ∈ D by rw [← e]; exact y.property⟩ : D) := by
  subst D
  rfl

def sheets (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    components univ j p ≃ Fiber (δ j) p :=
  Equiv.ofBijective (fun i => ⟨sheet j p i,rfl⟩) (by
    constructor
    · exact fun _ _ e => sheet_injective j p (congrArg Subtype.val e)
    rintro ⟨z,hz⟩
    rw [fibre_out] at hz
    obtain ⟨i,rfl⟩ := hz
    exact ⟨i,rfl⟩)

def componentFibre (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    ConnectedComponents (Fiber j p) ≃ Fiber (δ j) p :=
  (componentsCongr (univ_inter (Fiber j p)).symm).trans (sheets j p)

theorem componentFibre_mk (y : Fiber j p) :
    (componentFibre j p (ConnectedComponents.mk y)).val = π j y := by
  unfold componentFibre
  rw [Equiv.trans_apply,componentsCongr_mk]
  exact sheet_mk (⟨y.val,trivial,y.property⟩ : points univ j p)

theorem preconnected_iff_components (S : Set Y) :
    _root_.IsPreconnected S ↔ Subsingleton (ConnectedComponents S) := by
  rw [isPreconnected_iff_preconnectedSpace,preconnectedSpace_iff_connectedComponent]
  constructor
  · intro h
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨b,rfl⟩ := ConnectedComponents.surjective_coe y
    rw [ConnectedComponents.coe_eq_coe',h]
    exact trivial
  intro h x
  exact eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.mp (h.elim _ _)
end Oka.Grauert.Normalize
