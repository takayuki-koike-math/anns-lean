module

public import Oka.UniformLocalFamily

/-! Cartan A in the precise germ coordinates used for arbitrary families, on an arbitrary Stein open set. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

include D

theorem stein_span (H : IsStein A) (hM : Coherent R M) (x : X) :
    spanOf c (id : Sec M ⊤ → Sec M ⊤) x = ⊤ := by
  let _ := structureAt c M x
  obtain ⟨I,fI,s,U,i,h⟩ := D.compact_theoremA H hM (isCompact_singleton (x := x))
  have hx := i (mem_singleton x)
  have e : spanOf c s x = ⊤ := by
    have t := germs_generate c h hx
    have k : germs c (fun j => rst M (le_top (a := U)) (s j)) hx =
        germs c s (show x ∈ (⊤ : Opens X) from trivial) :=
      funext fun _ => ComplexStalk.at_res c le_top hx _
    rw [k] at t
    exact t
  exact eq_top_iff.mpr (e.ge.trans (subfamily c id s x))

theorem open_span (H : SteinOpen A U) (hM : Coherent R M) (hp : p ∈ U) :
    familyAt c (id : Sec M U → Sec M U) hp = ⊤ := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let x : U := ⟨p,hp⟩
  let P := Open.restrict U M
  let d := subScalars U c
  let f := localSections U (id : Sec M U → Sec M U)
  let _ := structureAt d P x
  have e : spanOf d f x = ⊤ := by
    apply eq_top_iff.mpr
    rw [← stein_span (openThick D U) d H (Open.coherent U hM) x]
    apply Submodule.span_mono
    rintro _ ⟨v,rfl⟩
    let w : Sec M (up U ⊤) := v
    have k : f (rst M (up_top U) w) = v := by
      change rst M (up_le U) (rst M (up_top U) w) = w
      rw [rst_rst,rst_id]
    exact ⟨_,congrArg (ComplexStalk.germ d P (show x ∈ (⊤ : Opens U) from trivial)) k⟩
  let _ := structureAt c M p
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨z,rfl⟩ := (StalkModule.fromOpen c M U x).surjective y
  have k := opens_span c U (id : Sec M U → Sec M U) x
  change StalkModule.fromOpen c M U x z ∈ (familyAt c (id : Sec M U → Sec M U) x.property : Set _)
  rw [← k]
  exact ⟨z,e.ge Submodule.mem_top,rfl⟩
end Oka.Grauert.Uniformity
