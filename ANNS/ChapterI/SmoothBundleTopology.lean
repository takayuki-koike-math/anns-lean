module

public import ANNS.ChapterI.SmoothBundleSections

/-! # Independence of bundle coordinates and covering, ANNS I.8.14

The canonical map between any two coordinate covers preserves the actual global
section. Both compatible-family spaces are Fréchet, and their point evaluations
are continuous. Therefore the canonical linear equivalence and its inverse have
closed graphs and are continuous. No refinement, transition estimate, or gluing
assumption is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C D : CoordinateCover (E := E) (r := r) B)

instance compatible_continuousSMul_real : ContinuousSMul ℝ C.compatible :=
  IsScalarTower.continuousSMul ℂ

instance compatible_locallyConvex_real : LocallyConvexSpace ℝ C.compatible := by
  have hp := withSeminorms_pi (fun j : C.Index ↦ withSeminorms_pi
    (fun _i : Fin r ↦ withSeminorms (C.chart j).open_target (C.compact j)))
  exact (Topology.IsInducing.subtypeVal.withSeminorms
    (f := C.compatible.subtype) hp).toLocallyConvexSpace

/-- The actual compatible-family topology is complete, countably based, Hausdorff and locally convex. -/
theorem frechet : CompleteSpace C.compatible ∧ FirstCountableTopology C.compatible ∧
    T2Space C.compatible ∧ LocallyConvexSpace ℝ C.compatible :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

/-- A linear map preserving the actual glued section has a closed graph. -/
theorem continuous_of_glue_eq (g : C.compatible →ₗ[ℂ] D.compatible)
    (hg : ∀ f, D.glue (g f) = C.glue f) : Continuous g := by
  apply FrechetClosedGraph.continuous_of_graph_closed (g.restrictScalars ℝ)
  have hc : IsClosed {p : C.compatible × D.compatible | ∀ x, D.glue p.2 x = C.glue p.1 x} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun x ↦ ?_
    let : T2Space (B x) := FiberBundle.t2Space (Fin r → ℂ) B x
    exact isClosed_eq ((D.globalEvaluation x).continuous.comp continuous_snd)
      ((C.globalEvaluation x).continuous.comp continuous_fst)
  convert hc using 1
  ext p
  change (p.2 = g p.1) ↔ ∀ x, D.glue p.2 x = C.glue p.1 x
  constructor
  · intro hp x
    rw [hp,hg]
  · intro hp
    apply D.glue_injective
    funext x
    exact (hp x).trans (congrFun (hg p.1) x).symm

variable [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

def changeCoverEquiv : C.compatible ≃ D.compatible := C.sectionEquiv.trans D.sectionEquiv.symm

theorem glue_changeCover (f : C.compatible) :
    D.glue (C.changeCoverEquiv D f) = C.glue f :=
  congrArg (fun s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B ↦ (s : ∀ x,B x))
    (D.glue_sectionFamily (C.glueSection f))

def changeCoverLinearEquiv : C.compatible ≃ₗ[ℂ] D.compatible where
  toEquiv := C.changeCoverEquiv D
  map_add' f g := by
    apply D.glue_injective
    funext x
    change D.glue (C.changeCoverEquiv D (f+g)) x =
      D.glue (C.changeCoverEquiv D f + C.changeCoverEquiv D g) x
    rw [C.glue_changeCover D (f+g)]
    change C.globalEvaluation x (f+g) =
      D.globalEvaluation x (C.changeCoverEquiv D f + C.changeCoverEquiv D g)
    rw [map_add,map_add]
    change C.glue f x + C.glue g x =
      D.glue (C.changeCoverEquiv D f) x + D.glue (C.changeCoverEquiv D g) x
    rw [C.glue_changeCover D f,C.glue_changeCover D g]
  map_smul' a f := by
    apply D.glue_injective
    funext x
    change D.glue (C.changeCoverEquiv D (a • f)) x =
      D.glue (a • C.changeCoverEquiv D f) x
    rw [C.glue_changeCover D (a • f)]
    change C.globalEvaluation x (a • f) = D.globalEvaluation x (a • C.changeCoverEquiv D f)
    rw [map_smul,map_smul]
    change a • C.glue f x = a • D.glue (C.changeCoverEquiv D f) x
    rw [C.glue_changeCover D f]

/-- I.8.14: the canonical topological linear isomorphism preserves the actual global section. -/
def changeCover : C.compatible ≃L[ℂ] D.compatible where
  toLinearEquiv := C.changeCoverLinearEquiv D
  continuous_toFun := C.continuous_of_glue_eq D _ (C.glue_changeCover D)
  continuous_invFun := by
    apply D.continuous_of_glue_eq C (C.changeCoverLinearEquiv D).symm.toLinearMap
    intro f
    have h := C.glue_changeCover D ((C.changeCoverLinearEquiv D).symm f)
    change D.glue ((C.changeCoverLinearEquiv D) ((C.changeCoverLinearEquiv D).symm f)) = _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm

theorem changeCover_preserves_section (f : C.compatible) :
    D.glue (C.changeCover D f) = C.glue f := by
  exact C.glue_changeCover D f

/-- In particular the canonical maps commute for three choices of coordinates and covers. -/
theorem changeCover_trans (H : CoordinateCover (E := E) (r := r) B) (f : C.compatible) :
    D.changeCover H (C.changeCover D f) = C.changeCover H f := by
  apply H.glue_injective
  rw [D.changeCover_preserves_section H,C.changeCover_preserves_section D,
    C.changeCover_preserves_section H]

end ANNS.SmoothBundle.CoordinateCover
