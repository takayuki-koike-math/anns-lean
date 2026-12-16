module

public import Oka.SteinIdeal
public import Oka.ThickeningA

/-! Patching local data modulo a coherent submodule, including infinitesimal conditions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}


open Thickening

theorem patch_of_vanish (F : M.Submodule)
    (hv : Subsingleton ((ab F.toSheafOfModules).H 1)) (V : I → Opens X)
    (hc : ∀ x : X, ∃ i, x ∈ V i) (s : ∀ i, Sec M (V i))
    (he : ∀ i j (W : Opens X) (k : W ≤ V i) (l : W ≤ V j),
      rst M k (s i) - rst M l (s j) ∈ F.obj (op W)) :
    ∃ b : Sec M ⊤, ∀ i, rst M (le_top (a := V i)) b - s i ∈ F.obj (op (V i)) := by
  let q := cokernel.π F.ι
  let C := ShortComplex.mk F.ι q (cokernel.condition F.ι)
  let G := SheafOfModules.toSheaf.{0} R
  have hs : C.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel F.ι)
    (inferInstanceAs (Mono F.ι)) (inferInstanceAs (Epi q))
  have ht : (C.map G).ShortExact := by
    refine ShortComplex.ShortExact.mk'
      (hs.exact.map_of_mono_of_preservesKernel G hs.mono_f inferInstance)
      (inferInstanceAs (Mono (G.map C.f))) ?_
    rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hx
    obtain ⟨W,i,hw,u,hu⟩ := epi_lifts C.g hs.epi_g U t x hx
    exact ⟨W,i,⟨u,hu⟩,hw⟩
  have hq (W : Opens X) (t : Sec M W) : action q W t = 0 ↔ t ∈ F.obj (op W) := by
    constructor
    · intro h
      obtain ⟨u,hu⟩ := ab_exact (U := W) ht t h
      have e : (u : Sec F.toSheafOfModules W).val = t := hu
      exact e ▸ (u : Sec F.toSheafOfModules W).property
    · intro h
      exact congrArg (fun g : F.toSheafOfModules ⟶ cokernel F.ι => action g W ⟨t,h⟩)
        (cokernel.condition F.ι)
  have e (i j : I) (W : Opens X) (k : W ≤ V i) (l : W ≤ V j) :
      rst _ k (action q (V i) (s i)) = rst _ l (action q (V j) (s j)) := by
    rw [← action_res,← action_res,← sub_eq_zero,← map_sub]
    exact (hq W _).mpr (he i j W k l)
  obtain ⟨u,hu⟩ := rr_glue (ab (cokernel F.ι)) V (fun _ => le_top)
    (fun x _ => hc x) (fun i => action q (V i) (s i)) e
  obtain ⟨b,hb⟩ := lift_of_vanish ht hv u
  refine ⟨b,fun i => (hq _ _).mp ?_⟩
  rw [map_sub,action_res,sub_eq_zero]
  exact (congrArg (Cartan.rr (ab (cokernel F.ι)) (le_top (a := V i))) hb).trans (hu i)

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem Thickening.patch (D : Thickening R A) (H : IsStein A)
    (F : M.Submodule) (hF : Coherent R F.toSheafOfModules) (V : I → Opens X)
    (hc : ∀ x : X, ∃ i, x ∈ V i) (s : ∀ i, Sec M (V i))
    (he : ∀ i j (W : Opens X) (k : W ≤ V i) (l : W ≤ V j),
      rst M k (s i) - rst M l (s j) ∈ F.obj (op W)) :
    ∃ b : Sec M ⊤, ∀ i, rst M (le_top (a := V i)) b - s i ∈ F.obj (op (V i)) :=
  patch_of_vanish F (D.theoremB H hF Nat.one_pos) V hc s he

end Oka.Stein
