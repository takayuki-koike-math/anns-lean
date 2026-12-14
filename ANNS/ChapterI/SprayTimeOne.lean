module

public import ANNS.ChapterI.HomogeneousSpray

/-! # I.8.3–6. A smooth family through time one near the zero section -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Spray

variable {S : Spray E}

/-- Solutions on an open time interval containing the entire unit segment. -/
structure Family (S : Spray E) where
  base : Set (E × E)
  open_base : IsOpen base
  path : E × E → ℝ → E × E
  initial : ∀ z ∈ base, path z 0=z
  solves : ∀ z ∈ base, ∀ t ∈ Ioo (-2:ℝ) 2, S.Solves (path z) t
  smooth : ContDiffOn ℝ ∞ (uncurry path) (base ×ˢ Ioo (-2:ℝ) 2)

def Family.endPoint (F : Family S) (z : E × E) := (F.path z 1).1

theorem Family.endPoint_smooth (F : Family S) : ContDiffOn ℝ ∞ F.endPoint F.base :=
  (F.smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun x hx ↦ ⟨hx,show (1:ℝ) ∈ Ioo (-2) 2 by constructor <;> norm_num⟩)).fst

theorem Family.zero (F : Family S) {x : E} (hx : (x,0) ∈ F.base) :
    F.endPoint (x,0)=x := by
  have h0 : (0:ℝ) ∈ Ioo (-2) 2 := by constructor <;> norm_num
  have h1 : (1:ℝ) ∈ Ioo (-2) 2 := by constructor <;> norm_num
  have hu := (F.solves _ hx 0 h0).1
  rw [F.initial _ hx] at hu
  exact congrArg Prod.fst (unique isOpen_Ioo isPreconnected_Ioo (F.solves _ hx)
    (fun t _ ↦ stationary (x:=x) hu t) h0 (F.initial _ hx) h1)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem local_solution {x : E} (hx : x ∈ S.domain) (v : E) :
    ∃ ε : ℝ, 0<ε ∧ ∃ γ : ℝ → E × E, γ 0=(x,v) ∧ ∀ t ∈ Ioo (-ε) ε, S.Solves γ t := by
  obtain ⟨ε,V,φ,hz,hφ,_⟩ := ChapterI.corollary_4_19
    (S.isOpen.prod isOpen_univ) S.field_smooth (show (x,v) ∈ S.domain ×ˢ univ from ⟨hx,trivial⟩)
  exact ⟨ε,hφ.time_pos,fun t ↦ φ t (x,v),hφ.initial _ hz,
    fun t ht ↦ ⟨(hφ.mapsTo t ht _ hz).1,hφ.hasDeriv _ hz t ht⟩⟩

theorem short_time {a t ε : ℝ} (ha : |a|<ε/2) (ht : t ∈ Ioo (-2:ℝ) 2) :
    a*t ∈ Ioo (-ε) ε := by
  apply abs_lt.mp
  rw [abs_mul]
  have hm := mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg a)
  linarith

theorem family_exists {x : E} (hx : x ∈ S.domain) :
    ∃ F : Family S, (x,0) ∈ F.base := by
  obtain ⟨ε,V,φ,hz,hφ,hsm,_⟩ := ChapterI.corollary_4_19
    (S.isOpen.prod isOpen_univ) S.field_smooth (show (x,(0:E)) ∈ S.domain ×ˢ univ from ⟨hx,trivial⟩)
  have he := hφ.time_pos
  let a := ε/4
  have ha : 0<a := by unfold a;positivity
  have hs : |a|<ε/2 := by rw [abs_of_pos ha];unfold a;linarith
  let W := scale a⁻¹ ⁻¹' V
  let γ (z : E × E) (t : ℝ) := scale a (φ (a*t) (scale a⁻¹ z))
  have hz' : (x,(0:E)) ∈ W := by simpa [W,scale] using hz
  refine ⟨⟨W,hφ.open_domain.preimage (smooth_scale a⁻¹).continuous,γ,?_,?_,?_⟩,hz'⟩
  · intro z h
    unfold γ
    rw [mul_zero,hφ.initial _ h,scale_inverse ha.ne']
  · intro z h t ht
    have ht' := short_time hs ht
    have sol : S.Solves (fun u ↦ φ u (scale a⁻¹ z)) (a*t) :=
      ⟨(hφ.mapsTo _ ht' _ h).1,hφ.hasDeriv _ h _ ht'⟩
    exact sol.rescale
  · have hmap : ContDiff ℝ ∞ (fun q : (E × E) × ℝ ↦ (a*q.2,scale a⁻¹ q.1)) :=
      (contDiff_const.mul contDiff_snd).prodMk ((smooth_scale _).comp contDiff_fst)
    exact (smooth_scale a).comp_contDiffOn (hsm.comp hmap.contDiffOn
      (fun _ h ↦ ⟨short_time hs h.2,h.1⟩))

end Spray

end ANNS.NormalGeometry
