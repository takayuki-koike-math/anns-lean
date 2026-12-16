module

public import ANNS.ChapterII.LocalDRTerm
public import ANNS.ChapterI.NativePrimalPresheaf

/-! # ANNS II.3.65, II.3.73. Smooth scalar multiplication on open bundle-valued forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Forms
open BundleConnection.Primal NativePrimalPresheaf Bundle
variable {r : ℕ} {F : X → Type} [∀ x,NormedAddCommGroup (F x)]
    [∀ x,NormedSpace ℝ (F x)] [∀ x,NormedSpace ℂ (F x)] [∀ x,IsScalarTower ℝ ℂ (F x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) F)] [FiberBundle (Fin r → ℂ) F]
    [VectorBundle ℂ (Fin r → ℂ) F]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) F)

def multiply (p : ℕ) (U : Opens X) (g : (smooth E X).ring ⊤) :
    Open.Space A U p →ₗ[ℂ] Open.Space A U p where
  toFun α := ⟨fun x ↦ glob g x • α.val x,by
    intro j
    have h : ContDiffOn ℝ ∞ (fun y ↦ glob g ((A.chart j).symm y)) (A.chart j).target :=
      contMDiffOn_iff_contDiffOn.mp ((glob_smooth g).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (A.modelCover.chart_smooth j)))
    apply ((h.mono (show (Open.domain A U j : Set E) ⊆ _ from fun _ h ↦ h.1)).smul
      (α.property.1 j)).congr
    intro y _
    let z := glob g ((A.chart j).symm y)
    exact (Open.coordinate_congr_at A _ (z • α.val) j y rfl).trans
      (congrFun (map_smul (coordinateLM A j) z α.val) y),by
    intro x hx
    simp only [α.property.2 x hx,smul_zero]⟩
  map_add' α β := Subtype.ext (funext fun x ↦ smul_add (glob g x) (α.val x) (β.val x))
  map_smul' z α := Subtype.ext (funext fun x ↦ smul_comm (glob g x) z (α.val x))

omit [T2Space X] [SigmaCompactSpace X] in
theorem multiply_apply (p : ℕ) (U : Opens X) (g : (smooth E X).ring ⊤)
    (s : Open.Space A U p) (x : X) : (multiply A p U g s).val x = glob g x • s.val x := rfl

def weights (p : ℕ) : Weights E (presheaf A p) where
  glues := glues_of_augmentation _ (fun D ↦ presheaf_augmentationExact A D p)
  act := multiply A p
  congr U a b h s := Open.ext A fun x hx ↦
    congrArg (fun z : ℂ ↦ z • (show Open.Space A U p from s).val x) (h hx)
  add U a b s := Open.ext A fun x _ ↦
    add_smul (glob a x) (glob b x) ((show Open.Space A U p from s).val x)
  mul U a b s := Open.ext A fun x _ ↦
    mul_smul (glob a x) (glob b x) ((show Open.Space A U p from s).val x)
  const U z s := rfl
  natural {V U} i f s := by
    apply Open.ext A
    intro x hx
    change (Open.restriction A V U i (multiply A p U f s)).val x =
      (multiply A p V f (Open.restriction A V U i s)).val x
    rw [Open.restriction_apply A V U i _ hx,multiply_apply,multiply_apply,
      Open.restriction_apply A V U i _ hx]

end Forms

end ANNS.ChapterII.LocalDeRham
