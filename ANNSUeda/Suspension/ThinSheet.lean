module

public import ANNSUeda.Suspension.Annuli

/-! # ANNS IV.7. Injectivity of both annular charts over the base. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {ε : ℝ} {ζ ξ : ℂ}

def sheet (ζ : ℂ) := logarithm ζ + S.τ

theorem proj_sheet (ζ : ℂ) : S.base (S.sheet ζ) = S.projection ζ := by
  rw [sheet,map_add,S.tau,add_zero];rfl

structure Thin (D : Set ℂ) : Prop where
  opened : IsOpen D
  nonzero : ∀ ξ ∈ D, ξ ≠ 0
  inside : ∀ ξ ∈ D, S.sheet ξ ∈ S.strip
  small : ∀ ζ ∈ D,∀ ξ ∈ D,(S.sheet ζ).im < (S.sheet ξ).im + S.τ.im

theorem thinA : S.Thin S.innerA where
  opened := S.open_innerA
  nonzero _ := S.inner_ne_zero
  inside ζ h := by
    obtain ⟨hl,hr⟩ := S.inner_height h
    apply S.contains <;> rw [sheet,Complex.add_im] <;> linarith
  small ζ h ξ k := by
    simp only [sheet,Complex.add_im]
    linarith [(S.inner_height h).2,(S.inner_height k).1]

theorem thinB (he : S.Narrow ε) : S.Thin (collar ε) where
  opened := open_collar ε
  nonzero _ := S.collar_ne_zero he
  inside ζ h := by
    obtain ⟨hl,hr⟩ := S.collar_height he h
    unfold sheet strip
    simp only [mem_ofPred_eq,Complex.add_im]
    constructor <;> linarith [S.upper]
  small ζ h ξ k := by
    simp only [sheet,Complex.add_im]
    linarith [(S.collar_height he h).2,(S.collar_height he k).1,S.upper]

theorem cylinder_unique (he : S.base z = S.base w) (h : z.im = w.im) :
    cyl z = cyl w := by
  obtain ⟨m,n,hn⟩ := S.period_iff.mp (by rw [map_sub,he,sub_self] : S.base (z-w) = 0)
  have k := congrArg Complex.im hn
  simp only [Complex.sub_im,h,sub_self,Complex.add_im,Complex.mul_im,Complex.intCast_im,
    Complex.intCast_re,zero_add,zero_mul,add_zero] at k
  have h0 : n = 0 := by
    exact_mod_cast (mul_eq_zero.mp k.symm).resolve_right S.upper.ne'
  rw [h0,Int.cast_zero,zero_mul,add_zero] at hn
  exact cyl_eq.mpr ⟨m,sub_eq_iff_eq_add.mp hn⟩

theorem cylinder_sheet {ζ : ℂ} (h : ζ ≠ 0) :
    cyl (S.sheet ζ - S.τ) = ζ := by rw [sheet,add_sub_cancel_right,cyl_log h]

theorem injective_proj {D : Set ℂ} (h : S.Thin D) : InjOn S.projection D := by
  intro ζ hz ξ hx he
  have he' : S.base (S.sheet ζ) = S.base (S.sheet ξ) := by rw [S.proj_sheet,S.proj_sheet,he]
  have hs : (S.sheet ζ).im = (S.sheet ξ).im := by
    rcases S.alternatives (h.inside _ hz) (h.inside _ hx) he' with hh|hh|hh
    · exact hh
    · exact (h.small _ hx _ hz).ne hh |>.elim
    · exact (h.small _ hz _ hx).ne hh |>.elim
  have hg := S.cylinder_unique (z := S.sheet ζ - S.τ) (w := S.sheet ξ - S.τ)
    (by rw [map_sub,map_sub,he']) (by rw [Complex.sub_im,Complex.sub_im,hs])
  rwa [S.cylinder_sheet (h.nonzero _ hz),S.cylinder_sheet (h.nonzero _ hx)] at hg

end Data

end
end ANNS.ChapterIV.Suspension
