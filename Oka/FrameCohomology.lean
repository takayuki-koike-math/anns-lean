module

public import Oka.FrameClasses
public import Oka.FrameMatrices

/-! Use the actual stalk of a homology sheaf as the recipient of the comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}

def stalk_classes {C : Tower S} {N : SheafOfModules.{0} S}
    (H : Model (C.d n) (C.d (n+1)) N O) (hp : p ∈ O) :
    let _ := StalkRing.ring D p
    Classes (cochains D c C p) n (StalkModule.constants c p) (G c N p) := by
  let _ := StalkRing.ring D p
  refine {
    cl := (classes c H hp).toAddMonoidHom
    scales := ?_
    onto := classes_onto c H hp
    exact := classes_zero c H hp }
  intro z x
  let y : CZ c (C.d (n+1)) p := x
  let w : CZ c (C.d (n+1)) p := (StalkModule.constants c p) z • x
  have e : w = z • y := by
    apply Subtype.ext
    exact constant_action c _ p z x.val
  exact (congrArg (classes c H hp) e).trans (map_smul (classes c H hp) z y)

def Classes.via {R k Z T : Type} [CommRing R] [Field k] [AddCommGroup Z] [Module k Z]
    [AddCommGroup T] [Module k T] {C : Cochains R} {e : k →+* R}
    (H : Classes C n e Z) (f : Z ≃ₗ[k] T) : Classes C n e T where
  cl := f.toLinearMap.toAddMonoidHom.comp H.cl
  scales r x := by
    change f (H.cl _) = r • f (H.cl _)
    rw [H.scales,map_smul]
  onto := f.surjective.comp H.onto
  exact x := (map_eq_zero_iff f f.injective).trans (H.exact x)
end Oka.Grauert.Perfect
