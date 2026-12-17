module

public import ANNS.ChapterIII.ClutchingData

/-! # ANNS III.2.25. A continuous logarithm on the annulus gives an additive Čech cocycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass


abbrev W : Fin 2 → Opens Line := small

def logEdge (l : C(Ann,ℂ)) (i j : Fin 2) (x : Space 1) :=
  branch 0 l i x - branch 0 l j x

theorem logEdge_cont (l : C(Ann,ℂ)) (i j : Fin 2) :
    ContinuousOn (logEdge l i j) ((small i : Set (Space 1)) ∩ small j) := by
  by_cases h : i = j
  · subst j; unfold logEdge; simp only [sub_self]; exact continuousOn_const
  exact ((branch_cont 0 l i).sub (branch_cont 0 l j)).mono (overlap_le h)

def logs (l : C(Ann,ℂ)) : A (scalars Line) W 1 :=
  fun t ↦ ⟨fun x ↦ logEdge l (t 0) (t 1) x.val,
    (logEdge_cont l _ _).comp_continuous continuous_subtypeVal
      (fun x ↦ ⟨x.property 0,x.property 1⟩)⟩

theorem logs_closed (l : C(Ann,ℂ)) : d (scalars Line) W 1 (logs l) = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext a; fin_cases a <;> rfl⟩
  let T := meet W ![i,j,k]
  have f : T ≤ W i := fun _ hx ↦ hx 0
  have g : T ≤ W j := fun _ hx ↦ hx 1
  have h : T ≤ W k := fun _ hx ↦ hx 2
  apply Subtype.ext
  funext x
  let v := fun u : (continuousValues Line ℂ).group T ↦ u.val x
  refine (congrArg v (OrderedCech.delta_one _ _ (logs l) i j k f g h)).trans ?_
  change logEdge l j k x - logEdge l i k x + logEdge l i j x = 0
  unfold logEdge
  abel

theorem logs_exp (g : WindMap) (l : C(Ann,ℂ)) (hl : ∀ z, Exp (l z) = g z) :
    cm W (exponential Line) 1 (logs l) = edges (X := Line) (clutch g) := by
  funext t
  apply Subtype.ext
  funext x
  apply Additive.toMul.injective
  change Exp (logEdge l (t 0) (t 1) x.val) =
    branch 1 g (t 0) x.val / branch 1 g (t 1) x.val
  by_cases h : t 0 = t 1
  · rw [logEdge,h,sub_self,div_eq_mul_inv,mul_inv_cancel]
    exact exp_zero
  have hx : x.val ∈ overlap := overlap_le h ⟨x.property 0,x.property 1⟩
  have he (i : Fin 2) : Exp (branch 0 l i x.val) = branch 1 g i x.val := by
    by_cases hi : i = 1
    · rw [branch,branch,ite_eq_left hi,ite_eq_left hi,onOverlap,onOverlap,
        dite_eq_left hx,dite_eq_left hx,hl]
    · rw [branch,branch,ite_eq_right hi,ite_eq_right hi,exp_zero]
  rw [logEdge,exp_sub,he,he]


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
