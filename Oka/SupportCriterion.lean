module

public import Oka.SupportFrames

/-! Finite presentations on the target from shrinkings covering the support. The ordered complex is bounded even if the fibre misses the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut.Supported
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} A.R} {N : SheafOfModules.{0} R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {sm : Montel.Smooth B}



theorem presentation (C : SteinPair A p) (g : Map A B f)
    (b : Atlas B) (c : LocalCuts B) (hM : Coherent A.R M)
    (hc : C.Covers f M) (q : ℕ) (e : Input sm C g M) :
    ∃ U : Opens Y, p ∈ U ∧
      Nonempty (Window (Cech.H g.ringMap (injectiveResolution M) q) U) := by
  obtain ⟨E⟩ := e
  let basis := tests b c C.base
  have h : Carries M (pre f C.base) (C.s.toList.toFinset.sup C.small) := by
    simpa using (show Carries M (pre f C.base) (C.s.sup C.small) from hc)
  have h' : Carries M (pre f C.base) (C.s.toList.toFinset.sup C.large) := by
    simpa using C.covers_large hc
  have cmp : Comparison (first (C.reduction g M)) basis :=
    Cut.comparison (Cech.comparison_on_support g.ringMap C.le basis h
      (fun _ hv => C.leray g hM hv.1))
  let m := C.s.toList.length + (q+1)
  have he : Estimates (first (C.reduction g M)) basis p m := by
    apply estimates b c p E cmp
    intro V x
    funext t
    have ht := t.bound
    change m + 1 ≤ C.s.toList.length at ht
    unfold m at ht
    omega
  exact window he cmp C.mem (Nat.le_add_left _ _)
    (Cut.model (Cech.model_on_support g.ringMap _ q basis h' (fun _ hw => (C.leray g hM hw.1).1)))

theorem of_base (g : Map A B f) (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M)
    (hM : Coherent A.R M) (c : LocalCuts B) (d : Base sm) (q : ℕ) :
    Coherent B.R (imageModule g q M) := by
  apply Transfer.coherent_via_iso (Cech.iso g.ringMap (injectiveResolution M) q)
  apply coherent_of_windows b.coherent
  intro p
  obtain ⟨C,hC,e⟩ := graph_input g a hf hM d p
  exact presentation C g b c hM hC q e

end Oka.Grauert.Cut.Supported
