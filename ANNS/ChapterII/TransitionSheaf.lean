module

public import ANNS.ChapterII.TransitionEdges
public import ANNS.ChapterII.TransitionLogData
public import ANNS.ChapterII.CechGlobalComparison

/-! # Mini-Exercise II.3.88(i). Injectivity on actual sheaf cohomology

In place of a Leray hypothesis on the constant sheaves over stars, use the
degree-one comparison II.3.79 and lift a cocycle after refinement. Exactness
then detects the kernel in degree two.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

variable {ι : Type} {U : ι → Opens X}
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]

theorem lift_refined [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (b : X) (h : SimpleNeighborhoods X) (hu : iSup U = ⊤)
    (a : A (GX X UnitGroup) U 1) (ha : d (GX X UnitGroup) U 1 a = 0) :
    ∃ (V : X → Opens X) (_ : iSup V = ⊤) (r : OrderedCech.Refinement U V)
      (s : A (GX X ℂ) V 1), d (GX X ℂ) V 1 s = 0 ∧
        cm V (localExp X).g 1 s = pull (GX X UnitGroup).obj r 1 a := by
  obtain ⟨W,p,l,ho,hc,hr,hl,hadd,hex⟩ :=
    log_data b h (flatData hu a ha) (flatData_flat hu a ha)
  let V (i : X) : Opens X := ⟨W i,ho i⟩
  have hv : iSup V = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (hc x))
  let r : OrderedCech.Refinement U V := ⟨p,hr⟩
  let s : A (GX X ℂ) V 1 := fun t ↦
    ⟨fun x ↦ l (t 0) (t 1) x.val,(hl _ _).comp_continuous (show Continuous
      (fun x : meet V t ↦ (⟨x.val,x.property 0,x.property 1⟩ : ↥(W (t 0) ∩ W (t 1))))
      from continuous_subtypeVal.subtype_mk _)⟩
  have hs (i j x : X) (hi : x ∈ V i) (hj : x ∈ V j) : value s i j x = l i j x := by
    have hx : x ∈ meet V ![i,j] := by
      intro k
      fin_cases k
      · exact hi
      · exact hj
    exact value_eq s ![i,j] ⟨x,hx⟩
  refine ⟨V,hv,r,s,closed_of_add s ?_,?_⟩
  · intro i j k x hi hj hk
    rw [hs i j x hi hj,hs j k x hj hk,hs i k x hi hk,hadd]
  · funext t
    apply Subtype.ext
    funext x
    apply Additive.toMul.injective
    exact (hex (t 0) (t 1) x.val (x.property 0) (x.property 1)).trans
      (congrArg Additive.toMul (value_eq a (r.index ∘ t) ⟨x.val,refine_le r t x.property⟩))

variable [ConnectedSpace X]

theorem localExp_surjective (h : Triangulable X) :
    Function.Surjective (Sheaf.H.map.{0} (localExp X).g 1) := by
  obtain ⟨_,⟨T⟩⟩ := h
  let := metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let := locally_path_connected T
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  intro y
  obtain ⟨D,z,rfl⟩ := (global_onto_criterion (GX X UnitGroup) 1).mp
    (global_bijective (GX X UnitGroup) 1).2 y
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨V,hv,r,s,hs,he⟩ := lift_refined (Classical.arbitrary X)
    (simple_neighborhoods T) D.total a ha
  refine ⟨kappa (GX X ℂ) 1 hv (cl s hs),?_⟩
  refine (kappa_natural (localExp X).g hv (cl s hs)).symm.trans ?_
  refine Eq.trans ?_ (kappa_refine r D.total hv (cl a ha))
  apply congrArg (kappa (GX X UnitGroup) 1 hv)
  rw [cl_cm,cl_pull]
  exact cl_eq_mk _ _ _ _ he

theorem localExp_boundary_zero (h : Triangulable X) (y : Hs (GX X UnitGroup) 1) :
    Sheaf.H.δ (localExp_exact X) 1 2 rfl y = 0 := by
  obtain ⟨x,rfl⟩ := localExp_surjective h y
  exact connectingS_zero (localExp_exact X) x

/-- The canonical inclusion of locally constant integer coefficients into complex
coefficients induces an injection in degree two, with only H₁ assumed finite type. -/
theorem mini_exercise_3_88_i (h : Triangulable X) :
    Function.Injective (Sheaf.H.map.{0} (coefficient X (fromInteger ℂ 1)) 2) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (localExp_exact X) x hx (show 1+1 = 2 from rfl)
  exact hy.symm.trans (localExp_boundary_zero h y)

/-- Appendix pp.878–879. Naturality gives the lower connecting image zero.
Vanishing in degree one of the lower middle term suffices for injectivity. -/
theorem exponential_comparison (h : Triangulable X) {T : ShortComplex (AbSheaf X)}
    (ht : T.ShortExact) (f : localExp X ⟶ T) [Subsingleton (Hs T.X₂ 1)]
    (y : Hs (GX X UnitGroup) 1) : Sheaf.H.map f.τ₃ 1 y = 0 := by
  have hz : Sheaf.H.δ ht 1 2 rfl (Sheaf.H.map f.τ₃ 1 y) = 0 := by
    rw [Sheaf.H.δ_naturality 1 2 rfl (localExp_exact X) ht f, localExp_boundary_zero h, map_zero]
  obtain ⟨x,hx⟩ := Sheaf.H.longSequence_exact₃ ht _ rfl hz
  exact hx.symm.trans ((congrArg (Sheaf.H.map T.g 1) (Subsingleton.elim x 0)).trans (map_zero _))

end ANNS.ChapterII.Transition
