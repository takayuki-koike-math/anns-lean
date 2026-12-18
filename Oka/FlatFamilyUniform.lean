module

public import Oka.FlatFamilyJump

/-! One neighbourhood trivializes every higher direct image above the specified degree, with exact fibre ranks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect CohomologicalDimension LocalRank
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
include a b hf hM hc flat hr

theorem trivialize_above (q : ℕ) (p : Y) (e : p ∉ LocalBase.exceptional u M q) :
    ∃ (W : Opens Y), p ∈ W ∧ ∀ i > q,
      ImageRank.TrivialOn (Parameter.image u M i) W (h u M c b i p) := by
  have t := (tail_onto u c d a b hf hM hr p (fun x _ => flat x) q).mp e
  obtain ⟨V,m,hp,z⟩ := grauert_support_vanishing u a b hf p
  have he (i : {i : Fin m // q < i.val}) : ∃ U : Opens Y, p ∈ U ∧
      ImageRank.TrivialOn (Parameter.image u M i.val.val) U (h u M c b i.val.val p) :=
    rank u c d a b hf hM hc hr p (fun x _ => flat x) i.val.val
      (t i.val.val i.property.le) (fun j r => t j (by have := i.property; omega))
  choose U hu ht using he
  obtain ⟨W,j,hw,l⟩ := Thickening.refine_all hp hu
  refine ⟨W,hw,fun i hi => ?_⟩
  rcases lt_or_ge i m with lt|ge
  · exact ImageRank.TrivialOn.cut _ (ht ⟨⟨i,lt⟩,hi⟩) (l _)
  · have hz : ZeroOn (Parameter.image u M i) W :=
      ZeroOn.mono (z (L := M) subset_rfl hM i ge) j
    have w : ImageRank.TrivialOn (Parameter.image u M i) W 0 :=
      ⟨Empty,inferInstance,Fintype.card_empty,⟨trivialization _ (frame_empty _ hz)⟩⟩
    rw [size_eq u c d a b hf hM hr p (fun x _ => flat x) i (t i hi.le),
      LocalRank.size_of_near D c _ p b hc (show LocalRank.FreeNear _ _ 0 from ⟨W,hw,w⟩)]
    exact w
end Oka.Grauert.FlatFamily
