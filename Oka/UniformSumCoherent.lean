module

public import Oka.UniformSumStein

/-! Coherence of an arbitrary sum of coherent analytic subsheaves inside one coherent module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)

theorem generate_inside (L : M.Submodule) (s : I → Sec L.toSheafOfModules U)
    (h : ∀ p (hp : p ∈ U),
      stalkImage c L p = familyAt c (fun i => action L.ι U (s i)) hp) :
    Thickening.Generates L.toSheafOfModules s := by
  apply generates_of_germs c
  intro x hx
  let _ := structureAt c L.toSheafOfModules x
  let _ := structureAt c M x
  let f := FormalComparison.linear c x L.ι
  have inj : Function.Injective f := ComplexStalk.injective c L.ι x
  have e := h x hx
  rw [← image_span] at e
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨w,hw,hw'⟩ := e.le (LinearMap.mem_range_self f z)
  exact inj hw' ▸ hw

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (hM : Coherent R M) (K : T → M.Submodule)
variable (h : ∀ t, Coherent R (K t).toSheafOfModules)
include D c a hM h

theorem sum_coherent : Coherent R (⨆ t, K t).toSheafOfModules := by
  let L := ⨆ t, K t
  refine coherent_of_mono R L.ι (Thickening.finite_of ?_) hM
  intro p
  obtain ⟨U,V,i,hv,F,e⟩ := local_entries D c K h a hM p
  let s (l : F) : Sec L.toSheafOfModules U :=
    ⟨entries K U l.val,(le_iSup K l.val.1) (op U) (entry_mem K U l.val)⟩
  refine ⟨V,hv,F,inferInstance,fun l => rst _ i (s l),generate_inside c L _ ?_⟩
  intro x hx
  rw [e x hx]
  have he : germs c (fun l : F => entries K U l.val) (i hx) =
      germs c (fun l : F => action L.ι V (rst _ i (s l))) hx :=
    funext fun l => (ComplexStalk.at_res c i hx (entries K U l.val)).symm
  dsimp only [familyAt]
  rw [he]
end Oka.Grauert.Uniformity
