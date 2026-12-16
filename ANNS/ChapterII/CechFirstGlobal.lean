module

public import ANNS.ChapterII.CechLerayRefinement
public import Mathlib.Topology.Sheaves.LocallySurjective

/-! # ANNS II.3.79 and II.Ex.3. Global comparison in degree one on every space -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

theorem lift_section (f : F ⟶ G) [Epi f] (s : S G.obj ⊤) :
    ∃ (V : X → Opens X) (_ : iSup V = ⊤) (b : A F V 0),
      cm V f 0 b = augmentation G V s := by
  have hl := (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance
  have loc (x : X) : ∃ V : Opens X, x ∈ V ∧ ∃ a : S F.obj V,
      f.hom.app (op V) a = res G.obj le_top s := by
    obtain ⟨V,i,⟨a,ha⟩,hx⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp hl ⊤ s x trivial
    exact ⟨V,hx,a,ha⟩
  choose V hv a ha using loc
  have cv : iSup V = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hv x⟩)
  have j (t : Fin 1 → X) : meet V t ≤ V (t 0) := fun _ hx ↦ hx 0
  refine ⟨V,cv,fun t ↦ res F.obj (j t) (a (t 0)),?_⟩
  funext t
  have e := ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (j t)).op) (a (t 0))
  change f.hom.app _ (res F.obj (j t) _) = res G.obj (j t) (f.hom.app _ _) at e
  rw [ha,res_res] at e
  exact e

theorem global_degree_one_surj_step {T : ShortComplex (AbSheaf X)}
    (h : T.ShortExact) [Injective T.X₂] :
    Function.Surjective (globalMap T.X₁ 1) := by
  intro y
  obtain ⟨w,rfl⟩ := connectingS_surj h 0 y
  let e := Sheaf.H.equiv₀ T.X₃ (isTerminalTop (α := Opens X))
  have := h.epi_g
  obtain ⟨V,hv,b,hb⟩ := lift_section T.g (e w)
  obtain ⟨a,ha,he⟩ := shift_up h b (by rw [hb]; exact augmentation_closed T.X₃ V _)
  refine ⟨leg T.X₁.obj 1 hv (cl a ha),?_⟩
  rw [global_apply,boundary_on_sections h hv _ b hb a ha he.symm]
  exact congrArg (connectingS h 0) (e.symm_apply_apply w)

theorem global_degree_one_iso (F : AbSheaf X) : IsIso (globalMap F 1) := by
  have hs := global_degree_one_surj_step (T := row F) (seq F)
  have : Mono (globalMap F 1) := (AddCommGrpCat.mono_iff_injective _).mpr
    (global_degree_one_injective F)
  have : Epi (globalMap F 1) := (AddCommGrpCat.epi_iff_surjective _).mpr hs
  exact isIso_of_mono_of_epi _

end Comparison

end OrderedCech

end ANNS.ChapterII
