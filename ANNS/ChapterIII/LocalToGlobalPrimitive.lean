module

public import ANNS.ChapterIII.DolbeaultTrivialH
public import ANNS.ChapterIII.SheafConnecting

/-! # ANNS III.2.118. Gluing primitives by the H¹ obstruction, without a pure dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace FirstVanishing

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext

variable {Y : TopCat.{0}} {F G L : AbSheaf Y}

abbrev atHom (f : F ⟶ G) (U : Opens Y) : S F.obj U →+ S G.obj U :=
  (f.hom.app (Opposite.op U)).hom

theorem natural (f : F ⟶ G) {W U : Opens Y} (i : W ≤ U) (v : S F.obj U) :
    atHom f W (res F.obj i v) = res G.obj i (atHom f U v) :=
  ConcreteCategory.congr_hom (f.hom.naturality (homOfLE i).op) v

theorem vanish (f : F ⟶ G) (g : G ⟶ L) (h : f ≫ g = 0) (U : Opens Y) (v : S F.obj U) :
    atHom g U (atHom f U v) = 0 := by
  change atHom (f ≫ g) U v = _
  rw [h]
  rfl

theorem glue (f : F ⟶ G) [Mono f] (d : G ⟶ L) (hd : f ≫ d = 0)
    (hk : ∀ U (v : S G.obj U), atHom d U v = 0 → ∃ a, atHom f U a = v)
    (h : Subsingleton (Hs F 1)) (y : S L.obj ⊤)
    (hl : ∀ x : Y, ∃ U : Opens Y, x ∈ U ∧ ∃ v, atHom d U v = res L.obj le_top y) :
    ∃ v, atHom d ⊤ v = y := by
  choose U hu u e using hl
  let proj := cokernel.π f
  let D := ShortComplex.mk f proj (cokernel.condition f)
  have hD : D.ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
      (cokernelIsCokernel f)) ?_ ?_
    · exact inferInstanceAs (Mono f)
    · exact inferInstanceAs (Epi (cokernel.π f))
  have hc : (⊤ : Opens Y) ≤ iSup U := fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hu x⟩
  have compat : TopCat.Presheaf.IsCompatible (cokernel f).obj U
      (fun x ↦ atHom proj (U x) (u x)) := by
    intro i j
    let l : U i ⊓ U j ≤ U i := inf_le_left
    let r : U i ⊓ U j ≤ U j := inf_le_right
    change res (cokernel f).obj l (atHom proj _ (u i)) =
      res (cokernel f).obj r (atHom proj _ (u j))
    rw [← natural,← natural,← sub_eq_zero,← map_sub]
    obtain ⟨a,ha⟩ := hk _ (res G.obj l (u i) - res G.obj r (u j)) (by
      rw [map_sub,natural,natural,e i,e j,res_res,res_res,sub_self])
    rw [← ha]
    exact vanish f proj (cokernel.condition _) _ a
  obtain ⟨z,hz,_⟩ := TopCat.Sheaf.existsUnique_gluing' (cokernel f) U ⊤ (fun _ ↦ homOfLE le_top)
    hc _ compat
  obtain ⟨v,hv⟩ := (RealComparison.section_kernel hD z).mp
    (h.elim _ _)
  change atHom proj ⊤ v = z at hv
  refine ⟨v,TopCat.Sheaf.eq_of_locally_eq' L U ⊤ (fun _ ↦ homOfLE le_top) hc _ _ ?_⟩
  intro i
  change res L.obj (show U i ≤ ⊤ from le_top) (atHom d ⊤ v) = res L.obj le_top y
  rw [← natural,← e i]
  have hh : atHom proj (U i) (res G.obj le_top v) = atHom proj (U i) (u i) := by
    rw [natural,hv]
    exact hz i
  have eq := congrArg (atHom (cokernel.desc f d hd) (U i)) hh
  change atHom (cokernel.π f ≫ cokernel.desc f d hd) _ _ =
    atHom (cokernel.π f ≫ cokernel.desc f d hd) _ _ at eq
  rwa [cokernel.π_desc] at eq

end FirstVanishing

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
