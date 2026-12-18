module

public import Oka.FibreDimensionRestriction
public import Oka.AnalyticSpaceCoordinatesMorphism
public import Oka.AnalyticSpacePatchProduct
public import Oka.ThickeningFunctions

/-! Adjoining one scalar function to a holomorphic map realizes the level sections of its fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

abbrev target (Y : AnalyticSpace) := ProductPatch.space Y (Coordinates.space Unit)

def sliced (f : X ⟶ Y) (t : Coeff X.R ⊤) : X ⟶ target Y :=
  ProductPatch.pair f (Coordinates.morphism (fun _ : Unit => t))

theorem sliced_set (f : X ⟶ Y) (t : Coeff X.R ⊤) (x : X) :
    fibreSet (sliced f t) x =
      fibreSet f x ∩ {z | X.A.val (X.T.map ⊤ t) z = X.A.val (X.T.map ⊤ t) x} := by
  ext z
  let g := Coordinates.morphism (X := X) (fun _ : Unit => t)
  change (ProductPatch.pair f g).base z = (ProductPatch.pair f g).base x ↔
    f.base z = f.base x ∧ _
  rw [ProductPatch.pair_base,ProductPatch.pair_base,Prod.mk.injEq]
  apply and_congr_right
  intro _
  exact ⟨fun e => congrFun (congrArg Subtype.val e) (),fun k => Subtype.ext (funext fun _ => k)⟩

theorem sliced_iff (H : IsStein X.A) (f : X ⟶ Y) (x : X) (d : ℕ) :
    (d+1 : ℕ) < dimension f x ↔ ∀ t : Coeff X.R ⊤, d < dimension (sliced f t) x := by
  have e := AnalyticDimension.higher_iff X.atlas H (analytic_set f x)
    (show x ∈ fibreSet f x from rfl) d
  unfold dimension
  rw [e]
  constructor
  · intro h t
    rw [sliced_set]
    exact h _
  intro h s
  obtain ⟨t,rfl⟩ := X.T.map_surjective H X.coherent s
  have w := h t
  rwa [sliced_set] at w
end Oka.Grauert.AnalyticSpace.FibreDimension
