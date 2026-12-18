module

public import Oka.IdealBaseFinite

/-! Choosing finitely many generators only at the chosen point gives a map of quotients invertible all along its fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections Horseshoe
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

theorem Presents.fibre (h : Presents d (pulled u P) v) (hl : germIdeal p l = P p)
    {w : Adic.Q u M l ⟶ N} (hw : out u M l ≫ w = v) (x : X) (hx : f x = p) :
    Function.Injective (morph d x w) := by
  apply injective_factor d hw x
  intro z hz
  apply ((finite_pulled u d M l).2 x z).mpr
  have r : germIdeal (f x) l = P (f x) := by rw [hx,hl]
  have e : pulled u (fun y => germIdeal y l) x = pulled u P x :=
    congrArg (Ideal.map (pullAt u x)) r
  exact (part_mono d M x e.ge) ((h.2 x z).mp hz)

variable [T2Space Y] [LocallyCompactSpace Y]
variable (hf : ProperSupport f M) (hM : Coherent R M) (hN : Coherent R N)

include hf hM hN in
theorem Presents.finite_model (b : Atlas B) (k : Global P)
    (h : Presents d (pulled u P) v) :
    ∃ (l : List (Coeff S ⊤)) (w : Adic.Q u M l ⟶ N), germIdeal p l = P p ∧
      out u M l ≫ w = v ∧ ∀ i, Function.Bijective (pushMap u i c p w) := by
  obtain ⟨l,j,e⟩ := k.at_point D b p
  obtain ⟨w,hw⟩ := (h.kills d).through u d j
  have := h.1
  have := epi_of_epi_fac hw
  have hQ : Coherent R (Adic.Q u M l) := Adic.coherent T M hM _
  have hK := kernel_coherent w hQ hN
  have hF := hf.mono ((Principal.support_kernel w).trans (epi_support M (out u M l)))
  have hA := kernel_away p w d hK.1 (h.fibre u p d e hw)
  exact ⟨l,w,e,hw,fun i => derived_bijective u i c p w hF hA⟩
end Oka.Grauert.IdealFamily
