module

public import Oka.IdealLocalChart

/-! Pointwise base change for a locally generated ideal, with no global generators or Stein hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

include a b hf hM hr

theorem local_at (hN : Coherent R N) (l : Local P)
    (h : Presents d (pulled u P) v)
    (flat : p ∈ zeros P → FlatAlong u M p d)
    (surj : p ∈ zeros P → Function.Surjective (FlatFamily.beta u M c a b q p)) :
    At c P (higher u q v) p := by
  obtain ⟨V,hv,t⟩ := l.near p
  obtain ⟨W,j,o⟩ := closed_near D b p (maximal D p) (maximal_atPoint D p) hv
  let _ := W.U.isOpen.locallyCompactSpace
  let _ := (pre f W.U).isOpen.locallyCompactSpace
  apply (higher_open u q c W.U W.x (v := v) (P := P)).mp
  apply at_point (openLift u W.U) q (subScalars W.U c) W.x (subScalars (pre f W.U) d)
    (sub_atlas a (pre f W.U)) (sub_atlas b W.U) (hf.restrict W.U)
    (Open.coherent _ hM) (Open.coherent W.U hr) (Open.coherent _ hN)
    (t W.U j) (h.on_source u W.U d)
  · intro y
    exact (LocalBase.along u M W.U d W.x).mpr (flat ((inside_zero W.U W.x P).mp y))
  · intro y
    have hp := (inside_zero W.U W.x P).mp y
    exact (beta_on_chart u q c p d a b hf hM hr (flat hp) W o).mp (surj hp)
end Oka.Grauert.IdealFamily
