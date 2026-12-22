module

public import ANNS.ChapterIII.PoleSmoothGerms

/-! # ANNS V.4.6. Finite smooth weights supported in adapted windows -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}

/-- Only finiteness near the compact center is used. We do not assume that
the ambient space is countable at infinity. -/
structure Windows where
  labels : Finset S
  index : S → J
  bump : S → X → ℝ
  regular : ∀ a, A.RealCOn ∞ (bump a) univ
  support : ∀ a (z : S), z.val ∈ tsupport (bump a) → z ∈ P.U (index a)
  covers : ∀ z : S, ∃ a ∈ labels, bump a z.val = 1

theorem has_windows [T2Space X] [CompactSpace S] : Nonempty (Windows P) := by
  have ho (z : S) : ∃ i, z ∈ P.U i := Opens.mem_iSup.mp (by rw [P.cover]; trivial)
  choose I hI using ho
  have hb (a : S) : ∃ r : X → ℝ, A.RealCOn ∞ r univ ∧
      (∀ z : S, z.val ∈ tsupport r → z ∈ P.U (I a)) ∧
      ∀ᶠ z in 𝓝 a, r z.val = 1 := by
    obtain ⟨W,hW,e⟩ := isOpen_induced_iff.mp (P.U (I a)).isOpen
    have hw : a.val ∈ W := show a ∈ Subtype.val ⁻¹' W by rw [e]; exact hI a
    let d := A.chart a.val
    obtain ⟨r,hr,_,hs,hc⟩ := smooth_cutoff (A.admits_chart a.val) (A.mem a.val) hW hw
      (q := fun _ => (1:ℝ)) contDiff_const
    refine ⟨r,hr,fun z hz => ?_,?_⟩
    · change z ∈ (P.U (I a) : Set S)
      rw [← e]
      exact hs hz
    refine (continuous_subtypeVal.tendsto a).eventually (show ∀ᶠ y in 𝓝 a.val, r y = 1 from ?_)
    filter_upwards [d.e.open_source.eventually_mem (A.mem a.val),
      (d.e.continuousAt (A.mem a.val)).eventually hc] with y hy he
    change r (d.e.symm (d.e y)) = 1 at he
    rwa [d.e.left_inv hy] at he
  choose r hr hs he using hb
  choose T ht hu hx using fun a => mem_nhds_iff.mp (he a)
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover T hu
    (fun a _ => mem_iUnion.mpr ⟨a,hx a⟩)
  refine ⟨L,I,r,hr,hs,?_⟩
  intro z
  obtain ⟨a,ha,e⟩ := mem_iUnion₂.mp (hL (mem_univ z))
  exact ⟨a,ha,ht a e⟩

namespace Windows
variable {P} (D : Windows P)

def total (x : X) : ℂ := ∑ a ∈ D.labels, (D.bump a x : ℂ) * (D.bump a x : ℂ)

def alpha (a : S) (x : X) : ℂ :=
  (D.bump a x : ℂ) * (D.bump a x : ℂ) * (D.total x)⁻¹

theorem total_nice (x : X) : Nice A D.total x :=
  nice_sum (F := fun a y => (D.bump a y : ℂ) * (D.bump a y : ℂ)) D.labels
    fun a _ => (of_real (D.regular a x trivial)).mul (of_real (D.regular a x trivial))

theorem total_ne (z : S) : D.total z.val ≠ 0 := by
  obtain ⟨a,ha,e⟩ := D.covers z
  have h : 0 < ∑ b ∈ D.labels, D.bump b z.val * D.bump b z.val := by
    apply Finset.sum_pos' (fun b _ => mul_self_nonneg _)
    exact ⟨a,ha,by rw [e,one_mul]; exact one_pos⟩
  unfold total
  exact_mod_cast h.ne'

theorem near_total (z : S) : ∀ᶠ y in 𝓝 z.val, D.total y ≠ 0 :=
  (D.total_nice z.val).continuousAt.eventually_ne (D.total_ne z)

theorem alpha_nice (a : S) (hx : D.total x ≠ 0) : Nice A (D.alpha a) x :=
  have h := of_real (D.regular a x trivial)
  (h.mul h).mul (nice_inv (D.total_nice x) hx)

theorem sum_one (hx : D.total x ≠ 0) : ∑ a ∈ D.labels, D.alpha a x = 1 := by
  unfold alpha
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hx

theorem near_zero {a : S} (h : z ∉ P.U (D.index a)) : ∀ᶠ y in 𝓝 z.val, D.alpha a y = 0 := by
  have hn := mt (D.support a z) h
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
  change D.bump a y = 0 at hy
  simp only [alpha,hy,Complex.ofReal_zero,zero_mul]

end Windows

end ANNS.ChapterIII.UedaLevi
