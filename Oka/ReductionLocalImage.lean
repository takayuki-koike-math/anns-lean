module

public import Oka.ReductionCech
public import Oka.GrauertProperSupport
public import Oka.OpenSupportEquality

/-! On a neighbourhood of each point, the higher image of a sheaf from the reduction agrees with its reduced image after restriction of scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Reduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Layers Cech CoverComplex
open Stein.Open Locality
variable {p : Y} (u : Lift T D g) (M : SheafOfModules.{0} A.R) (q : ℕ)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (b : Atlas B) (hM : Coherent A.R M)


omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y] in
theorem support_forget (T : Thickening R A) :
    moduleSupport ((Layers.forget T).obj M) = moduleSupport M := rfl

def onPair (C : SteinPair A p) (h : C.Covers f M) :
    Open.restrict C.base (Parameter.image u ((Layers.forget T).obj M) q) ≅
      Open.restrict C.base ((Layers.forget D).obj (imageModule g q M)) := by
  let k : C.Covers f ((Layers.forget T).obj M) :=
    C.covers_of_le h (support_forget M T).le
  let l := C.s.toList
  let d := Atlas.tests b C.base
  have hm := Layers.restriction T hM
  let v := CoverComplex.compareOnSupport u.σ _ q d (Supported.carries C k le_rfl)
    (fun _ hw => Supported.leray (T := T) C g hm hw)
  refine v.symm ≪≫ (resF C.base S).mapIso (reducedIso u M C.small l q) ≪≫
    CoverComplex.compareOnSupport (bottom D g) M q d (Supported.carries C h le_rfl) ?_ ≪≫
    (resF C.base S).mapIso (derivedBottom D g M q).symm
  intro W _ hw
  exact Cech.Leray.of_intersections (by simpa [l] using (C.acyclic g hM hw).2)

include b hM in
theorem on_support (a : Atlas A) (hf : ProperSupport f M) (p : Y) :
    p ∈ moduleSupport (Parameter.image u ((Layers.forget T).obj M) q) ↔
      p ∈ moduleSupport (imageModule g q M) := by
  obtain ⟨C,hc⟩ := hf.cover a p
  let x : C.base := ⟨p,C.mem⟩
  have e := support_iso (onPair u M q b hM C hc)
  exact (open_support C.base x _).symm.trans
    ((Set.ext_iff.mp e x).trans ((open_support C.base x _).trans
      (Set.ext_iff.mp (support_forget (imageModule g q M) D) p)))

end Oka.Grauert.Reduction
