module

public import Oka.GenerationPush
public import Oka.ThickeningA
public import Oka.LocalSpan

/-! A section-generated module detects morphisms on global sections, both locally and in the categorical formulation of Theorem A. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type}

def Evaluation (M : SheafOfModules.{0} R) : SheafOfModules.free M.sections ⟶ M :=
  M.freeHomEquiv.symm (id : M.sections → M.sections)

def Killed (v : M ⟶ N) : Prop :=
  ∀ s : Sec M ⊤, action v ⊤ s = 0

theorem local_zero (h : Generated M x) {v : M ⟶ N} (e : Killed v)
    (t : Sec M U) (hx : x ∈ U) :
    ∃ (P : Opens X) (i : P ≤ U), x ∈ P ∧ rst N i (action v U t) = 0 := by
  obtain ⟨P,i,hp,hs⟩ := h t hx
  refine ⟨P,i,hp,?_⟩
  rw [← action_res]
  apply (show spanAt M (id : Sec M ⊤ → Sec M ⊤) (le_top (a := P)) ≤
    LinearMap.ker (action v P) from ?_) hs
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  change action v P (rst M le_top s) = 0
  rw [action_res,e s,rst_zero]

theorem epi_of_generated (h : ∀ x, Generated M x) : Epi (Evaluation M) := by
  apply SiteSections.freeHom_epi_of_covering_span
  intro U s p hp
  obtain ⟨W,k,hw,e⟩ := h p s hp
  refine ⟨W,homOfLE k,?_,hw⟩
  change rst M k s ∈ Submodule.span (Coeff R W)
    (show Set (Sec M W) from Set.range (fun z : M.sections => z.val (op W)))
  exact Submodule.span_mono (by rintro _ ⟨z,rfl⟩; exact ⟨asSection z,rfl⟩) e

theorem generated_of_epi (h : Epi (Evaluation M)) (x : X) : Generated M x := by
  let G : M.GeneratingSections := { I := M.sections, s := id, epi := h }
  intro W t hx
  obtain ⟨P,j,e,hp⟩ := SiteSections.span_cover M G W t x hx
  refine ⟨P,j.le,hp,?_⟩
  change rst M j.le t ∈ Submodule.span (Coeff R P)
    (show Set (Sec M P) from Set.range (fun z : M.sections => z.val (op P))) at e
  refine Submodule.span_mono ?_ e
  rintro _ ⟨s,rfl⟩
  exact ⟨s.val (op ⊤),s.property (homOfLE (le_top (a := P))).op⟩

theorem evaluation_iff : Epi (Evaluation M) ↔ ∀ x, Generated M x :=
  ⟨generated_of_epi,epi_of_generated⟩

theorem detects (h : Epi (Evaluation M)) {v : M ⟶ N} (e : Killed v) : v = 0 := by
  rw [← cancel_epi (Evaluation M),comp_zero]
  apply N.freeHomEquiv.injective
  funext s
  change SheafOfModules.sectionsMap (Evaluation M ≫ v)
    (SheafOfModules.freeSection s) = SheafOfModules.sectionsMap 0 (SheafOfModules.freeSection s)
  ext U
  have w := SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
    (id : M.sections → M.sections) s
  have b : action (Evaluation M) U.unop
      ((SheafOfModules.freeSection (R := R) s).val U) = s.val U :=
    congrArg (fun g : M.sections => g.val U) w
  change action v U.unop (action (Evaluation M) U.unop _) = 0
  rw [b]
  let i : U.unop ≤ (⊤ : Opens X) := le_top
  have eq : rst M i (s.val (op ⊤)) = s.val U := s.property (homOfLE i).op
  rw [← eq,action_res,e _,rst_zero]
end Oka.Grauert.Generation
