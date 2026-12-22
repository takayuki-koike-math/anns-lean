module

public import ANNS.ChapterIII.RealAtlas
public import ANNS.ChapterI.SmoothMetricExistence

/-! # ANNS III.2.154. Tangent rotations and compatible local forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ComplexTangent ComplexGeometry Filter Set Bundle ANNS.OrthogonalSplitting
open scoped ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

abbrev V (n : ℕ) [ChartedSpace (R n) X] (x : X) := TangentSpace 𝓘(ℝ,R n) x

def rot (n : ℕ) [ChartedSpace (R n) X] (x : X) : V n x →L[ℝ] V n x := J n

theorem frame_rotate (p x : X) (hx : x ∈ (coord d p).source) (u : R n) :
    letI := charted d
    letI := real d
    let T := (trivializationAt (R n) (V n) p).continuousLinearMapAt ℝ x
    T (rot n x u) = J n (T u) := by
  let := charted d
  let := real d
  let L := trivializationAt (R n) (V n) p
  have hb : x ∈ L.baseSet := by
    rw [show L.baseSet = (coord d p).source from
      TangentBundle.trivializationAt_baseSet (I:=𝓘(ℝ,R n)) p]
    exact hx
  have h (w : V n x) : L.continuousLinearMapAt ℝ x w =
      fderiv ℝ (coord d p ∘ (coord d x).symm) (coord d x x) w := by
    rw [L.continuousLinearMapAt_apply_of_mem ℝ hb]
    have he := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I:=𝓘(ℝ,R n))
      p (⟨x,w⟩ : TangentBundle 𝓘(ℝ,R n) X))
    simp only [mfld_simps,fderivWithin_univ] at he
    exact he
  change L.continuousLinearMapAt ℝ x (rot n x u) = J n (L.continuousLinearMapAt ℝ x u)
  rw [h,h]
  have hm : x ∈ (coord d x).source := d.mem x
  exact commute d x p ⟨(coord d x).map_source hm,by
    change (coord d x).symm (coord d x x) ∈ (coord d p).source
    rw [(coord d x).left_inv hm]
    exact hx⟩ u

theorem positive_rotation (n : ℕ) :
    ∃ g : Form (R n), Positive g ∧ ∀ u v, g (J n u) (J n v) = g u v := by
  obtain ⟨f,s,h⟩ := positive_exists (R n)
  refine ⟨f + f.bilinearComp (J n) (J n),⟨?_,?_⟩,?_⟩
  · intro u v
    exact congrArg₂ (· + ·) (s u v) (s (J n u) (J n v))
  · intro v hv
    refine add_pos_of_pos_of_nonneg (h v hv) (h (J n v) ?_).le
    intro he
    have hh := rotate_twice v
    rw [he,map_zero,eq_neg_iff_add_eq_zero,zero_add] at hh
    exact hv hh
  · intro u v
    change f (J n u) (J n v) + f (J n (J n u)) (J n (J n v)) =
      f u v + f (J n u) (J n v)
    rw [rotate_twice,rotate_twice,map_neg,map_neg,neg_apply,neg_neg,add_comm]

variable [ChartedSpace (R n) X]

def Compatible {x : X} (g : Bilinear (V n) x) : Prop :=
  Good g ∧ ∀ u v, g (rot n x u) (rot n x v) = g u v

theorem compatible_convex (x : X) : Convex ℝ {g : Bilinear (V n) x | Compatible g} := by
  intro f hf g hg a b ha hb hs
  refine ⟨good_convex (V:=V n) x hf.1 hg.1 ha hb hs,?_⟩
  intro u v
  simp only [add_apply,smul_apply,hf.2 u v,hg.2 u v]

end ANNS.ChapterIII.QConvexity.RealModel


