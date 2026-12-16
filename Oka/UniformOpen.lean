module

public import Oka.UniformFailure
public import Oka.StalkOpenEquiv

/-! On an open subspace the identification of stalk modules takes the span of all section germs to the original span. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank Stein.Open Locality
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)

variable (U : Opens X) (s : T → Sec M U)

def localSections (t : T) : Sec (Open.restrict U M) ⊤ :=
  rst M (up_le U) (s t)

theorem opens_germs (x : U) (t : T) :
    StalkModule.fromOpen c M U x
      (germs (subScalars U c) (localSections U s) (show x ∈ (⊤ : Opens U) from trivial) t) =
      germs c s x.property t := by
  exact (StalkModule.fromOpen_germ c M U x trivial (rst M (up_le U) (s t))).trans
    (ComplexStalk.at_res _ _ _ _)

theorem opens_span (x : U) :
    StalkModule.fromOpen c M U x '' (spanOf (subScalars U c) (localSections U s) x :
      Set (ComplexStalk.G (subScalars U c) (Open.restrict U M) x)) =
      (familyAt c s x.property : Set (ComplexStalk.G c M x.val)) := by
  let _ := structureAt c M x.val
  let _ := structureAt (subScalars U c) (Open.restrict U M) x
  let e := StalkModule.fromOpen c M U x
  let d := StalkRing.fromOpen R U x
  have sem (a : stalk (Open.ring U R) x) (y) : e (a • y) = d a • e y :=
    StalkModule.fromOpen_act c M U x a y
  let P := spanOf (subScalars U c) (localSections U s) x
  let Q := familyAt c s x.property
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    change e y ∈ Q
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨t,rfl⟩ := h
      exact (opens_germs c U s x t).symm ▸ family_mem c s x.property t
    | zero => rw [map_zero]; exact Q.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact Q.add_mem h k
    | smul a y _ h => rw [sem]; exact Q.smul_mem _ h
  intro y hy
  change ∃ z ∈ P, e z = y
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨t,rfl⟩ := h
    exact ⟨_,family_mem (subScalars U c) (localSections U s) trivial t,opens_germs c U s x t⟩
  | zero => exact ⟨0,P.zero_mem,map_zero e⟩
  | add y z _ _ h k =>
    obtain ⟨v,hv,rfl⟩ := h
    obtain ⟨w,hw,rfl⟩ := k
    exact ⟨_,P.add_mem hv hw,map_add e v w⟩
  | smul a y _ h =>
    obtain ⟨b,rfl⟩ := d.surjective a
    obtain ⟨v,hv,rfl⟩ := h
    exact ⟨_,P.smul_mem b hv,sem b v⟩
end Oka.Grauert.Uniformity
