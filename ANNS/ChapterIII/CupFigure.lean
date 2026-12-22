module

public import ANNS.ChapterIII.CupLocalParameters
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Separating functionals for lifted points in a projected tangent space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology

namespace ANNS.ChapterIII.IntersectionCup.Figure

abbrev Ambient (E : Type) := ℝ × E × ℝ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lift (z : E) : Ambient E := (1,z,‖z‖^2)

def Adapted (D : E →L[ℝ] E) (L : Ambient E →L[ℝ] ℝ) : Prop :=
  ∀ (c : ℝ) (z : E) (d : ℝ), L (c,z,d) = L (c,D z,d)

variable [FiniteDimensional ℝ E]

private theorem annihilator {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    {k : ℕ} (v : Fin k → G) (hk : k < Module.finrank ℝ G) :
    ∃ L : G →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ i, L (v i) = 0 := by
  let J : (G →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin k → ℝ) := {
    toFun := fun L i => L (v i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hJ : ¬Injective J := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one,Module.finrank_pi,
      Fintype.card_fin] at hh
    exact hk.not_ge hh
  unfold Injective at hJ
  push Not at hJ
  obtain ⟨L,K,hLK,hne⟩ := hJ
  exact ⟨L-K,sub_ne_zero.mpr hne,fun i => sub_eq_zero.mpr (congrFun hLK i)⟩

def project (D : E →L[ℝ] E) :
    Ambient E →ₗ[ℝ] Ambient (LinearMap.range D.toLinearMap) where
  toFun v := (v.1,D.toLinearMap.rangeRestrict v.2.1,v.2.2)
  map_add' v w := by simp
  map_smul' a v := by simp

omit [FiniteDimensional ℝ E] in
theorem project_surjective (D : E →L[ℝ] E) : Surjective (project D) := by
  rintro ⟨c,⟨z,hz⟩,d⟩
  obtain ⟨w,rfl⟩ := hz
  exact ⟨(c,w,d),rfl⟩

/-- An adapted unit normal exists even if the given lifted vectors
are dependent or were obtained from different projections. -/
theorem exists_normal (D : E →L[ℝ] E) (hD : ∀ z,D (D z) = D z) {p k : ℕ}
    (hpr : p ≤ Module.finrank ℝ (LinearMap.range D.toLinearMap)) (hk : k ≤ p+1)
    (v : Fin k → Ambient E) :
    ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧ Adapted D L ∧ ∀ i, L (v i) = 0 := by
  have hdim : k < Module.finrank ℝ (Ambient (LinearMap.range D.toLinearMap)) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
    omega
  obtain ⟨L,hL,hv⟩ := annihilator (project D ∘ v) hdim
  let T := (L.comp (project D)).toContinuousLinearMap
  have ht : T ≠ 0 := by
    intro he
    apply hL
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := project_surjective D w
    exact DFunLike.congr_fun he u
  have hn : 0 < ‖T‖ := (norm_pos_iff (a:=T)).mpr ht
  refine ⟨‖T‖⁻¹ • T,?_,?_,?_⟩
  · apply le_antisymm
    · refine (ContinuousLinearMap.opNorm_smul_le ‖T‖⁻¹ T).trans ?_
      rw [Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
    · have he := ContinuousLinearMap.opNorm_smul_le ‖T‖ (‖T‖⁻¹ • T)
      rw [smul_inv_smul₀ hn.ne',Real.norm_of_nonneg hn.le] at he
      exact (mul_le_mul_iff_right₀ hn).mp (by rwa [mul_one])
  · intro c z d
    have hp : project D (c,z,d) = project D (c,D z,d) :=
      Prod.ext rfl (Prod.ext (Subtype.ext (hD z).symm) rfl)
    exact congrArg (fun w => ‖T‖⁻¹ • L w) hp
  · intro i
    change ‖T‖⁻¹ • L ((project D ∘ v) i) = 0
    rw [hv,smul_zero]

omit [FiniteDimensional ℝ E] in
theorem lift_difference (u v : E) :
    lift (u+v) + lift (u-v) - (lift u + lift u) = (0,0,2*‖v‖^2) := by
  have h := parallelogram_law_with_norm_mul ℝ u v
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (1:ℝ)+1-(1+1) = 0
    ring
  · change (u+v)+(u-v)-(u+u) = 0
    abel
  · change ‖u+v‖^2+‖u-v‖^2-(‖u‖^2+‖u‖^2) = 2*‖v‖^2
    nlinarith

omit [FiniteDimensional ℝ E] in
theorem vanishing_germ (D : E →L[ℝ] E) (hn : ∃ v, D v ≠ 0)
    {L : Ambient E →L[ℝ] ℝ} (ha : Adapted D L) {x : E}
    (h : ∀ᶠ z in 𝓝 x,L (lift (D z)) = 0) : L = 0 := by
  have hx := h.self_of_nhds
  have hs (v : E) : ∃ t : ℝ, 0 < t ∧ L (lift (D (x+t • v))) = 0 ∧
      L (lift (D (x-t • v))) = 0 := by
    have hp : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0)
    have hm : Tendsto (fun t : ℝ => x-t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => x-t • v) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0)
    exact ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
      ((hp.eventually h).and (hm.eventually h))).exists
  have hquad : L (0,0,1) = 0 := by
    obtain ⟨v,hv⟩ := hn
    obtain ⟨t,ht,hp,hm⟩ := hs v
    rw [map_add] at hp
    rw [map_sub] at hm
    have he := congrArg L (lift_difference (D x) (D (t • v)))
    rw [map_sub,map_add,map_add,hp,hm,hx,add_zero,sub_zero] at he
    have hn' : 0 < 2*‖D (t • v)‖^2 := by
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      have := norm_pos_iff.mpr hv
      positivity
    have hh : (2*‖D (t • v)‖^2) * L (0,0,1) = 0 := by
      rw [← smul_eq_mul,← map_smul]
      simpa using he.symm
    exact (mul_eq_zero.mp hh).resolve_left hn'.ne'
  have hlast (d : ℝ) : L (0,0,d) = 0 := by
    simpa using (show L (d • (0,0,1)) = 0 by rw [map_smul,hquad,smul_zero])
  have hmid (z : E) : L (0,z,0) = 0 := by
    obtain ⟨t,ht,hp,_⟩ := hs z
    have he : lift (D (x+t • z)) = lift (D x) + t • (0,D z,0) +
        (0,0,‖D (x+t • z)‖^2-‖D x‖^2) := by
      rw [map_add,map_smul]
      simp [lift]
    rw [he,map_add,map_add,map_smul,hx,hlast,zero_add,add_zero,smul_eq_mul] at hp
    rw [ha]
    exact (mul_eq_zero.mp hp).resolve_left ht.ne'
  have hfirst : L (1,0,0) = 0 := by
    have he : lift (D x) = (1,0,0) + (0,D x,0) + (0,0,‖D x‖^2) := by simp [lift]
    rw [he,map_add,map_add,hmid,hlast,add_zero,add_zero] at hx
    exact hx
  apply ContinuousLinearMap.ext
  rintro ⟨c,z,d⟩
  have he : ((c,z,d) : Ambient E) = c • (1,0,0) + (0,z,0) + (0,0,d) := by simp
  change L (c,z,d) = 0
  rw [he,map_add,map_add,map_smul,hfirst,hmid,hlast,smul_zero,add_zero,add_zero]

/-- An adapted nonzero functional cannot vanish on any open patch of
the projected paraboloid. This also covers non-injective projections. -/
theorem dense_nonzero (D : E →L[ℝ] E)
    (hD : 0 < Module.finrank ℝ (LinearMap.range D.toLinearMap))
    {L : Ambient E →L[ℝ] ℝ} (hL : L ≠ 0) (ha : Adapted D L) :
    Dense {z : E | L (lift (D z)) ≠ 0} := by
  have hn : ∃ v, D v ≠ 0 := by
    have _ : Nontrivial (LinearMap.range D.toLinearMap) := Module.finrank_pos_iff.mp hD
    obtain ⟨z,hz⟩ := exists_ne (0 : LinearMap.range D.toLinearMap)
    obtain ⟨v,hv⟩ := z.property
    exact ⟨v,fun h => hz (Subtype.ext (hv.symm.trans h))⟩
  intro x
  by_contra hx
  apply hL
  apply vanishing_germ D hn ha (x:=x)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact not_not.mp fun h => hy (subset_closure h)

omit [FiniteDimensional ℝ E] in
theorem open_nonzero (D : E →L[ℝ] E) (L : Ambient E →L[ℝ] ℝ) :
    IsOpen {z : E | L (lift (D z)) ≠ 0} := by
  apply isOpen_ne_fun _ continuous_const
  unfold lift
  fun_prop

theorem dense_all {ι : Type} [Countable ι] (D : ι → E →L[ℝ] E)
    (L : ι → Ambient E →L[ℝ] ℝ)
    (hD : ∀ i, 0 < Module.finrank ℝ (LinearMap.range (D i).toLinearMap))
    (hL : ∀ i,L i ≠ 0) (ha : ∀ i,Adapted (D i) (L i)) :
    Dense {z : E | ∀ i,L i (lift (D i z)) ≠ 0} := by
  have _ := FiniteDimensional.completeSpace ℝ E
  exact (dense_iInter_of_isOpen (fun i => open_nonzero (D i) (L i))
    (fun i => dense_nonzero (D i) (hD i) (hL i) (ha i))).mono fun _ hz =>
      fun i => mem_iInter.mp hz i

end ANNS.ChapterIII.IntersectionCup.Figure
