module

public import Oka.IdealTowerFibre

/-! The intrinsic test is equivalent to bijectivity on the stalk of any presentation of the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

variable (k : FlatAlong u M p d) (hN : Coherent R N)
variable (l : Local P) (h : Presents d (pulled u P) v) (j : P p = maximal D p)
include a b hf hM hr k hN l h j

theorem local_maximal :
    Function.Surjective (pushMap u q c p v) ↔
    Function.Surjective (FlatFamily.beta u M c a b q p) := by
  refine ⟨fun t => ?_,fun t =>
    (local_at u q c p d a b hf hM hr hN l h (fun _ => k) (fun _ => t)).1⟩
  obtain ⟨V,hv,z⟩ := l.near p
  obtain ⟨W,r,o⟩ := closed_near D b p (maximal D p) (maximal_atPoint D p) hv
  let _ := W.U.isOpen.locallyCompactSpace
  let _ := (pre f W.U).isOpen.locallyCompactSpace
  apply (beta_on_chart u q c p d a b hf hM hr k W o).mpr
  apply global_maximal (openLift u W.U) q (subScalars W.U c) W.x (subScalars (pre f W.U) d)
    (sub_atlas a (pre f W.U)) (sub_atlas b W.U) (hf.restrict W.U)
    (Open.coherent _ hM) (Open.coherent W.U hr) ((LocalBase.along u M W.U d W.x).mpr k)
    (Open.coherent _ hN) (z W.U r) (h.on_source u W.U d) (inside_maximal W.U W.x j)
  intro x
  obtain ⟨y,hy⟩ := t (imageOpen u N q c W.U W.x x)
  obtain ⟨s,hs⟩ := (imageOpen u M q c W.U W.x).surjective y
  exact ⟨s,(imageOpen u N q c W.U W.x).injective
    ((image_comm u q c W.U W.x v s).trans (by rw [hs]; exact hy))⟩

theorem maximal_iff :
    Function.Bijective (morph c p (comparison u q c d b l (h.kills d))) ↔
    Function.Surjective (FlatFamily.beta u M c a b q p) := by
  rw [comparison_iff u q c p d b l (h.kills d) (grauert_on_support u a b hf hM q).1]
  exact ⟨fun y => (local_maximal u q c p d a b hf hM hr k hN l h j).mp y.1,
    fun t => local_at u q c p d a b hf hM hr hN l h (fun _ => k) (fun _ => t)⟩
end Oka.Grauert.IdealFamily
