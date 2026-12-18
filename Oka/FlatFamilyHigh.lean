module

public import Oka.FlatFamilyRank
public import Oka.LocalBaseTail

/-! The cover length is a bound above which fibre comparison is onto, independently of scalar compatibility. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {J K : Type}
include a b hf hM hr

omit hr [SecondCountableTopology Y] in
theorem high (p : Y) (k : FlatAlong u M p d) :
    ∃ m, ∀ q ≥ m, Function.Surjective (beta u M c a b q p) := by
  let _ := StalkRing.ring D p
  obtain ⟨C,hC⟩ := hf.cover a p
  have ht := flat_terms u c d b hf hM k C.smallStein C.s.toList
  let E := terms u c C.small C.s.toList p M
  have v (j) (hj : C.s.toList.length + 1 ≤ j) : Subsingleton (E.X j) :=
    (Perfect.bounded u (M := M) (Ω := C.small) (l := C.s.toList)).at_stalk D c p j hj
  refine ⟨C.s.toList.length,fun q hq => ?_⟩
  have t : Presents E (q+1) ⊥ (Block.blank E (q+1)).out (Block.blank E (q+2)).out :=
    ⟨_,_,rfl,rfl,Step.blank _ (v _ (by omega)),.top _ (fun j hj => v j (by omega))⟩
  apply (fibre_previous u c a b hM ht C.smallStein (cover_chart C hC) C.mem q
    (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) t).mpr
  exact fun _ _ => ⟨0,map_zero _,fun i => i.elim⟩
end Oka.Grauert.FlatFamily
