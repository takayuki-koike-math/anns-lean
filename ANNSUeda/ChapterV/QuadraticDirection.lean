module

public import ANNSUeda.ChapterV.NoContact
public import ANNS.ChapterIII.AffineLeviTrace

/-! # ANNS V.4.6(ii). Choosing a complex tangent direction even at a critical level. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hypersurface ANNS.ChapterIII.Jet
open scoped Laplacian
namespace Arc
variable {F : H 2 → ℝ} {p v w : H 2}

def first : H 2 := ![1,0]
def last : H 2 := ![0,1]

theorem first_ne (t : ℂ) : first + t • last ≠ 0 := by
  intro e
  have h := congrFun e 0
  simp [first,last] at h

theorem last_ne : last ≠ 0 := by
  intro e
  have h := congrFun e 1
  simp [last] at h

theorem isotropic (B : ComplexBilin 2) : ∃ v : H 2,v ≠ 0 ∧ B v v = 0 := by
  by_cases h : B last last = 0
  · exact ⟨last,last_ne,h⟩
  let b := B first last + B last first
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (discrim (B last last) b (B first first)) (show 0 < (2 : ℕ) by decide)
  rw [sq] at hs
  let t := (-b+s)/(2*B last last)
  have ht := (quadratic_eq_zero_iff h hs.symm t).mpr (Or.inl rfl)
  refine ⟨first + t • last,first_ne t,?_⟩
  simp only [map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  unfold b at ht
  linear_combination ht

/-- The first-order term of the disc vanishes. The acceleration cancels
the pure quadratic part. At a critical point a null vector of the pure
part makes the acceleration unnecessary. -/
theorem choose_jet (L : H 2 →ₗ[ℂ] ℂ) (B : ComplexBilin 2) :
    ∃ v w : H 2,v ≠ 0 ∧ L v = 0 ∧ 4 * L w = -(B v v) := by
  by_cases h : L = 0
  · obtain ⟨u,hu,hq⟩ := isotropic B
    exact ⟨u,0,hu,by rw [h];rfl,by simp [hq]⟩
  obtain ⟨u,hu⟩ : ∃ u,L u ≠ 0 := by
    by_contra! he
    exact h (LinearMap.ext he)
  have hker : ∃ v,v ≠ 0 ∧ L v = 0 := by
    by_cases he : L last = 0
    · exact ⟨last,last_ne,he⟩
    refine ⟨_,first_ne (-(L first) / L last),?_⟩
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ he,add_neg_cancel]
  obtain ⟨v,hv,he⟩ := hker
  refine ⟨v,(-(B v v) / 4 / L u) • u,hv,he,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]
  ring

end Arc

end
end ANNS.ChapterV
