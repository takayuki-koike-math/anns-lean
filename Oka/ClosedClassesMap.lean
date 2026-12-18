module

public import Oka.ClosedChangeNatural
public import Oka.SubspaceLeray
public import Oka.SubspaceList

/-! Functorial maps on cohomology are linear over the base ring and commute with Leray's edge map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

def mapH (v : M ⟶ N) :
    let _ := over u q M
    let _ := over u q N
    (under M).H q →ₗ[Coeff S ⊤] (under N).H q := by
  let _ := over u q M
  let _ := over u q N
  exact {
    toFun := Sheaf.H.map (Canonical.mapAb v) q
    map_add' := map_add _
    map_smul' := fun z x => by
      change Sheaf.H.map ((SheafOfModules.toSheaf R).map v) q
        (Sheaf.H.map (mult M (pull u.σ ⊤ z)) q x) =
        Sheaf.H.map (mult N (pull u.σ ⊤ z)) q
          (Sheaf.H.map ((SheafOfModules.toSheaf R).map v) q x)
      rw [← Sheaf.H.map_comp_apply,mult_natural,Sheaf.H.map_comp_apply]
  }

theorem mapH_comp {P : SheafOfModules.{0} R} (v : M ⟶ N) (w : N ⟶ P)
    (x : (under M).H q) :
    mapH u q (v ≫ w) x = mapH u q w (mapH u q v x) := by
  change Sheaf.H.map ((SheafOfModules.toSheaf R).map (v ≫ w)) q x = _
  rw [Functor.map_comp,Sheaf.H.map_comp_apply]
  rfl

theorem edge_map (v : M ⟶ N) (x : (under M).H q) :
    edge u q N (mapH u q v x) =
      action (((direct u.σ).rightDerived q).map v) ⊤ (edge u q M x) :=
  (Leray.natural u.σ q v x).symm
end Oka.Grauert.ClosedChange
