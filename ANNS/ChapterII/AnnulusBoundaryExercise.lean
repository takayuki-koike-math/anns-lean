module

public import ANNS.ChapterII.AnnulusBoundaryCrossings

/-! # ANNS Exercise II.2(i–ii), pp. 328–329 and Appendix pp. 883–886

The target identification is characterized independently of the exponential
sequence by positive Čech evaluation. We give the formula for the actual
connecting map on H⁰ and recover the logarithm obstruction by exactness.
-/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext

/-- A prescribed integer-valued evaluation on cohomology is completely
determined by its values on Čech representatives along the positive loop. -/
theorem positive_unique (L : ZH → ℤ)
    (h : ∀ {ι : Type} {U : ι → Opens base} (hu : iSup U = ⊤) (P : Subdivision U)
      (a : A (GX base ℤ) U 1) (ha : d (GX base ℤ) U 1 a = 0),
      L (kappa (GX base ℤ) 1 hu (cl a ha)) = P.sum a) :
    L = positive := by
  funext z
  obtain ⟨w,rfl⟩ := (global_bijective (GX base ℤ) 1).2 z
  obtain ⟨D,b,rfl⟩ := global_rep (GX base ℤ) 1 w
  obtain ⟨a,ha,rfl⟩ := cl_surj b
  obtain ⟨P⟩ := exists_subdivision D.total
  rw [global_apply,h D.total P a ha,P.positive_kappa D.total a ha]

def section₀ := Sheaf.H.equiv₀.{0} units.sheaf (isTerminalTop (α := Opens base))

theorem exercise_II_2_i_derived (f : Sheaf.H.{0} units.sheaf 0) :
    positive (Sheaf.H.δ sequence_exact 0 1 rfl f) =
      -winding (loopClass (basedPhase (around (holomorphicMap (section₀ f)))
        (around_closed (holomorphicMap (section₀ f))))) := by
  rw [← exercise_II_2_i]
  exact congrArg (fun y ↦ positive (Sheaf.H.δ sequence_exact 0 1 rfl y))
    (section₀.symm_apply_apply f).symm

theorem boundary_zero_iff (f : HU) :
    delta f = 0 ↔ ∃ b : S additive.sheaf.obj ⊤, exponential.hom.app (op ⊤) b = f := by
  constructor
  · exact Sheaf.H.longSequence_equiv₀_exact₃ sequence_exact (isTerminalTop (α := Opens base)) f
  · rintro ⟨b,rfl⟩
    change connectingS sequence_exact 0
      ((Sheaf.H.equiv₀ units.sheaf (isTerminalTop (α := Opens base))).symm _) = 0
    rw [← Sheaf.H.equiv₀_symm_naturality]
    exact connectingS_zero sequence_exact _

theorem holomorphic_log_iff (f : HU) :
    (∃ b : S additive.sheaf.obj ⊤, exponential.hom.app (op ⊤) b = f) ↔
      wind (holomorphicMap f) = 0 := by
  rw [← boundary_zero_iff,← positive.injective.eq_iff,exercise_II_2_i,map_zero,neg_eq_zero]
  rfl

/-- A direct application of part (i) to the coordinate unit, as in the Appendix. -/
theorem exercise_II_2_ii_derived :
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧ ∀ z ∈ domain, Complex.exp (F z) = z := by
  rintro ⟨F,hF,he⟩
  let g (z : ℂ) := F z / period
  have hp : scalar.pred (fun x : (⊤ : Opens base) ↦ g (point x)) :=
    ⟨g,fun x ↦ ⟨((hF _ x.val.property).differentiableAt
      (open_domain.mem_nhds x.val.property)).div_const _,rfl⟩⟩
  let b : additive.group ⊤ := ⟨_,TopCat.PrelocalPredicate.sheafifyOf hp⟩
  have hb : exponential.hom.app (op ⊤) b = coordinate := by
    apply Subtype.ext
    funext x
    apply Additive.toMul.injective
    apply Units.ext
    change Complex.exp (F (point x) / period * period) = point x
    rw [div_mul_cancel₀ _ period_ne]
    exact he _ x.val.property
  have h := exercise_II_2_ii_boundary
  rw [(boundary_zero_iff coordinate).mpr ⟨b,hb⟩,map_zero] at h
  norm_num at h

end ANNS.ChapterII.AnnularExponential
