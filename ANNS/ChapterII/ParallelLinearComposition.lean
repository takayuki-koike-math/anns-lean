module

public import ANNS.ChapterII.ParallelLinearMaps

/-! # ANNS II.3.65, II.3.73, II.3.83. Composition on fibers and canonical identity coefficient maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Rect.Hom

open Set Function Filter Topology CousinData CousinData.Cocycle
open scoped ContDiff Manifold
set_option synthInstance.maxSize 65536
variable {ι κ M N G H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {c : Cocycle ι M G} {d : Cocycle κ N H} {f : N → M}
    {r s : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)]

variable {Y τ K : Type*} [TopologicalSpace Y] [Group K] [TopologicalSpace K]
    {e : Cocycle τ Y K} {g : Y → N} {t : ℕ} [DistribMulAction K (Fin t → ℂ)]
    [SMulCommClass K ℂ (Fin t → ℂ)] (P : Hom c d f r s) (Q : Hom d e g s t)

theorem matrix_comp (i : ι) (j : κ) (k : τ) {x : Y} (hj : g x ∈ d.U j) :
    matrix c e (f ∘ g) (fun z ↦ (Q.val z).comp (P.val (g z))) i k x =
      (matrix d e g Q.val j k x).comp (matrix c d f P.val i j (g x)) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,matrix_apply,Function.comp_apply]
  erw [d.transition_inverse j (d.cover (g x)).choose hj (d.cover (g x)).choose_spec,
    inv_smul_smul]

def comp (hg : Continuous g) : Hom c e (f ∘ g) r t where
  val x := (Q.val x).comp (P.val (g x))
  property i k x hi hk := by
    obtain ⟨j,hj⟩ := d.cover (g x)
    filter_upwards [(hg.tendsto x).eventually ((d.isOpen_U j).eventually_mem hj),
      Q.parallel j k x hj hk,(hg.tendsto x).eventually (P.parallel i j (g x) hi hj)] with z hz hq hp
    rw [P.matrix_comp Q i j k hz,P.matrix_comp Q i j k hj,hq,hp]

def unit (hc : c.IsFlat) : FlatMaps.Along c c id where
  val _ := 1
  parallel i j x hi hj := by
    have h (y : M) (hi' : y ∈ c.U i) (hj' : y ∈ c.U j) :
        FlatMaps.change c c id (fun _ ↦ 1) i j y = c.transition j i y := by
      unfold FlatMaps.change
      rw [mul_one]
      exact c.cocycle _ _ _ _ hj' (c.cover y).choose_spec hi'
    rw [h x hi hj]
    filter_upwards [(c.isOpen_U i).eventually_mem hi,(c.isOpen_U j).eventually_mem hj,
      FlatMaps.transition_constant c hc j i hj hi] with y hy hz he
    exact (h y hy hz).trans he

def identity (hc : c.IsFlat) : Hom c c id r r :=
  ofAlong (unit hc)

theorem identity_apply (hc : c.IsFlat) (x : M) (v : Fin r → ℂ) :
    (identity hc).val x v = v := one_smul G v

theorem comp_apply (hg : Continuous g) (x : Y) (v : Fin r → ℂ) :
    (P.comp Q hg).val x v = Q.val x (P.val (g x) v) := rfl

theorem comp_id (hd : d.IsFlat) :
    P.comp (identity hd) continuous_id = P := by
  apply Subtype.ext
  funext x
  exact LinearMap.ext fun v ↦ identity_apply hd x _

theorem id_comp (hc : c.IsFlat) (hf : Continuous f) :
    (identity hc).comp P hf = P := by
  apply Subtype.ext
  funext x
  exact LinearMap.ext fun v ↦ congrArg (P.val x) (identity_apply hc _ v)

end ANNS.ChapterII.LocalDeRham.Rect.Hom
