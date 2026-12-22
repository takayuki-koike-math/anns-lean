module

public import ANNS.ChapterIII.RungeAffineApproximation
public import ANNS.ChapterIII.KodairaVeryAmple
public import ANNS.ChapterIII.OhsawaSectionFrame

/-! # ANNS III.2.179. Choosing the pole divisor as the first homogeneous coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveAtlas KodairaEmbedding
variable {L : HolBundle.Object A 1} {n : ℕ}

def addFirst (τ : Global L) (T : H n →ₗ[ℂ] Global L) : H (n+1) →ₗ[ℂ] Global L where
  toFun z := z 0 • τ + T (fun i => z i.succ)
  map_add' u v := by
    change (u 0 + v 0) • τ + T ((fun i : Fin n => u i.succ) + fun i => v i.succ) = _
    rw [add_smul,map_add]
    abel
  map_smul' c u := by
    change (c * u 0) • τ + T (c • fun i : Fin n => u i.succ) =
      c • (u 0 • τ + T (fun i => u i.succ))
    rw [map_smul,mul_smul,smul_add]

theorem addFirst_apply (τ : Global L) (T : H n →ₗ[ℂ] Global L) :
    addFirst τ T (Pi.single 0 1) = τ := by
  have he : (fun i : Fin n => (Pi.single 0 1 : H (n+1)) i.succ) = (0:H n) :=
    by funext i; simp [Fin.succ_ne_zero]
  change (Pi.single 0 1 : H (n+1)) 0 • τ + T _ = _
  rw [he,Pi.single_eq_same,map_zero,one_smul,add_zero]

theorem addFirst_surjective (τ : Global L) {T : H n →ₗ[ℂ] Global L} (ht : Surjective T) :
    Surjective (addFirst τ T) := by
  intro w
  obtain ⟨z,rfl⟩ := ht w
  refine ⟨Fin.cons 0 z,?_⟩
  simp [addFirst]

theorem realizes_first [T2Space X] [CompactSpace X] (h : Interpolates L) (τ : Global L) :
    ∃ (n : ℕ) (T : H (n+1) →ₗ[ℂ] Global L) (F : X → ℙ ℂ (H (n+1))),
      T (Pi.single 0 1) = τ ∧ Realizes T F := by
  let _ := finite_global L
  let T := (Module.finBasis ℂ (Global L)).equivFun.symm
  obtain ⟨F,hF⟩ := embedding_of_interpolation h (addFirst τ T.toLinearMap)
    (addFirst_surjective τ T.surjective)
  exact ⟨_,_,F,addFirst_apply τ T.toLinearMap,hF⟩

end ANNS.ChapterIII.CurveRunge
