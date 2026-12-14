module

public import ANNS.ChapterI.HilbertComplex

/-! # I.8.61: the energy identity on the actual operator domains

For two densely defined operators, the expression TT* + S*S is evaluated
only when both compositions are defined. Its kernel is exactly the harmonic
subspace. The geometric identification with the Hodge Laplacian still needs
the integration-by-parts and domain results for manifold forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped InnerProductSpace

namespace ANNS.Operator

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [CompleteSpace X] [CompleteSpace Y]
    (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hdS : Dense (S.domain : Set Y))

/-- All four domain conditions in TT* u + S*S u are explicit. -/
def laplacianAt (u : Y) (ht : u ∈ T.adjoint.domain) (hs : u ∈ S.domain)
    (htt : T.adjoint ⟨u,ht⟩ ∈ T.domain) (hss : S ⟨u,hs⟩ ∈ S.adjoint.domain) : Y :=
  T ⟨T.adjoint ⟨u,ht⟩,htt⟩ + S.adjoint ⟨S ⟨u,hs⟩,hss⟩

include hdT hdS

theorem laplacian_energy (u : Y) (ht : u ∈ T.adjoint.domain) (hs : u ∈ S.domain)
    (htt : T.adjoint ⟨u,ht⟩ ∈ T.domain) (hss : S ⟨u,hs⟩ ∈ S.adjoint.domain) :
    Hilbert.innerANNS (laplacianAt T S u ht hs htt hss) u =
      (‖T.adjoint ⟨u,ht⟩‖ : ℂ)^2 + (‖S ⟨u,hs⟩‖ : ℂ)^2 := by
  change inner ℂ u (T ⟨T.adjoint ⟨u,ht⟩,htt⟩ + S.adjoint ⟨S ⟨u,hs⟩,hss⟩)=_
  rw [inner_add_right,
    ← LinearPMap.adjoint_isFormalAdjoint hdT ⟨u,ht⟩ ⟨T.adjoint ⟨u,ht⟩,htt⟩,
    ← (LinearPMap.adjoint_isFormalAdjoint hdS).symm ⟨u,hs⟩ ⟨S ⟨u,hs⟩,hss⟩,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  rfl

theorem laplacian_energy_re (u : Y) (ht : u ∈ T.adjoint.domain) (hs : u ∈ S.domain)
    (htt : T.adjoint ⟨u,ht⟩ ∈ T.domain) (hss : S ⟨u,hs⟩ ∈ S.adjoint.domain) :
    (Hilbert.innerANNS (laplacianAt T S u ht hs htt hss) u).re =
      ‖T.adjoint ⟨u,ht⟩‖^2 + ‖S ⟨u,hs⟩‖^2 := by
  rw [laplacian_energy T S hdT hdS]
  simp [← Complex.ofReal_pow]

theorem laplacian_zero_iff (u : Y) (ht : u ∈ T.adjoint.domain) (hs : u ∈ S.domain)
    (htt : T.adjoint ⟨u,ht⟩ ∈ T.domain) (hss : S ⟨u,hs⟩ ∈ S.adjoint.domain) :
    laplacianAt T S u ht hs htt hss=0 ↔ T.adjoint ⟨u,ht⟩=0 ∧ S ⟨u,hs⟩=0 := by
  constructor
  · intro h
    have he := laplacian_energy_re T S hdT hdS u ht hs htt hss
    rw [h,Hilbert.innerANNS,inner_zero_right,Complex.zero_re] at he
    constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖T.adjoint ⟨u,ht⟩‖,
      sq_nonneg ‖S ⟨u,hs⟩‖]
  · rintro ⟨ht0,hs0⟩
    have ht' : (⟨T.adjoint ⟨u,ht⟩,htt⟩ : T.domain)=0 := Subtype.ext ht0
    have hs' : (⟨S ⟨u,hs⟩,hss⟩ : S.adjoint.domain)=0 := Subtype.ext hs0
    simp [laplacianAt,ht',hs']

theorem laplacian_zero_iff_harmonic (u : Y) (ht : u ∈ T.adjoint.domain) (hs : u ∈ S.domain)
    (htt : T.adjoint ⟨u,ht⟩ ∈ T.domain) (hss : S ⟨u,hs⟩ ∈ S.adjoint.domain) :
    laplacianAt T S u ht hs htt hss=0 ↔ u ∈ harmonic T S := by
  rw [laplacian_zero_iff T S hdT hdS]
  constructor
  · rintro ⟨hT,hS⟩
    exact ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨u,hs⟩,rfl,hS⟩,
      LinearPMap.mem_ker_iff.mpr ⟨⟨u,ht⟩,rfl,hT⟩⟩
  · rintro ⟨hS,hT⟩
    obtain ⟨v,hv,hTv⟩ := LinearPMap.mem_ker_iff.mp hT
    obtain ⟨w,hw,hSw⟩ := LinearPMap.mem_ker_iff.mp hS
    exact ⟨(congrArg T.adjoint (Subtype.ext hv)).trans hTv,
      (congrArg S (Subtype.ext hw)).trans hSw⟩

end ANNS.Operator
