module

public import ANNS.ChapterIII.LeviInertia

/-! # ANNS III.1.12–14. Rectangular matrices of tangent orthonormal bases -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

variable {m : ℕ} {T : Submodule ℂ (H n)}

abbrev Rect (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
abbrev coords (n : ℕ) := EuclideanSpace.equiv (Fin n) ℂ

def euclidSub (T : Submodule ℂ (H n)) :=
  T.map (coords n).symm.toLinearEquiv.toLinearMap

theorem euclidSub_finrank (T : Submodule ℂ (H n)) :
    Module.finrank ℂ (euclidSub T) = Module.finrank ℂ T :=
  ((coords n).symm.toLinearEquiv.submoduleMap T).finrank_eq.symm

theorem euclidSub_mem {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ euclidSub T ↔ v.ofLp ∈ T := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · exact fun h ↦ ⟨v.ofLp,h,rfl⟩

structure Frame (T : Submodule ℂ (H n)) (U : Rect n m) : Prop where
  unit : Uᴴ * U = 1
  mem : ∀ i, U.col i ∈ T
  dim : Module.finrank ℂ T = m

theorem frame_exists (hd : Module.finrank ℂ T = m) : ∃ U : Rect n m, Frame T U := by
  let V := euclidSub T
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr ((euclidSub_finrank _).trans hd))
  let U : Rect n m := Matrix.of fun i j ↦ (b j).val i
  refine ⟨U,?_,fun j ↦ euclidSub_mem.mp (b j).property,hd⟩
  ext i j
  rw [Matrix.one_apply]
  change star (b i).val.ofLp ⬝ᵥ (b j).val.ofLp = _
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
  exact b.inner_eq_ite i j

variable {U V : Rect n m}

theorem Frame.image (h : Frame T U) (w : H m) : U *ᵥ w ∈ T := by
  rw [← NormalCoordinates.coordinates_sum w,mulVec_sum]
  apply Submodule.sum_mem
  intro i _
  rw [mulVec_smul,e,mulVec_single_one]
  exact T.smul_mem (w i) (h.mem i)

theorem Frame.injective (h : Frame T U) : Function.Injective U.toLin' := by
  intro u v he
  simpa only [toLin'_apply,mulVec_mulVec,h.unit,one_mulVec] using congrArg (Uᴴ *ᵥ ·) he

theorem Frame.range (h : Frame T U) : LinearMap.range U.toLin' = T := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w,rfl⟩
    exact h.image w
  · rw [LinearMap.finrank_range_of_inj h.injective,Module.finrank_pi,Fintype.card_fin,h.dim]

theorem Frame.project (h : Frame T U) (v : H n) (hv : v ∈ T) : U *ᵥ Uᴴ *ᵥ v = v := by
  rw [← h.range] at hv
  obtain ⟨w,rfl⟩ := hv
  rw [toLin'_apply,mulVec_mulVec w,h.unit,one_mulVec]

theorem Frame.transition (h : Frame T U) (g : Frame T V) :
    ∃ P : unitaryGroup (Fin m) ℂ, V = U * P.val := by
  let P := Uᴴ * V
  have e : U * P = V := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,show P = Uᴴ * V from rfl,← mulVec_mulVec,
      mulVec_single_one]
    exact h.project _ (g.mem i)
  refine ⟨⟨P,mem_unitaryGroup_iff'.mpr ?_⟩,e.symm⟩
  change (Uᴴ * V)ᴴ * P = 1
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,e,g.unit]

end ANNS.ChapterIII.Hypersurface
