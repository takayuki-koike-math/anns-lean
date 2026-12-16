module

public import Oka.EmbeddingConsequences

/-! A bound on local embedding dimension suffices. The d functions initially used to
describe the germs at a point need only be defined on a neighbourhood of that point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}


/-- Each germ is a holomorphic function of d local sections. Redundant coordinates
may be added to reach exactly d. -/
def EmbeddingDimensionLE (A : Functions X) (d : ℕ) : Prop :=
  ∀ p, ∃ (W : Opens X) (hp : p ∈ W) (b : Fin d → Coeff A.R W),
    ∀ (U : Opens X) (_ : p ∈ U) (a : Coeff A.R U), ∃ g : (Fin d → ℂ) → ℂ,
      AnalyticAt ℂ g (fun k => A.ev ⟨p,hp⟩ (b k)) ∧
      ∀ᶠ y in 𝓝 p, ∀ (hy : y ∈ W) (hy' : y ∈ U),
        A.ev ⟨y,hy'⟩ a = g (fun k => A.ev ⟨y,hy⟩ (b k))

section
variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

omit [FiniteDimensional ℂ Z] in
theorem generalized_inverse (L : Z →L[ℂ] V) : ∃ B : V →L[ℂ] Z, ∀ v, L (B (L v)) = L v := by
  let f := L.toLinearMap
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨y,x,hy⟩
    exact ⟨x,Subtype.ext hy⟩
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  obtain ⟨v,hv⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  refine ⟨LinearMap.toContinuousLinearMap (u.comp v),fun x => ?_⟩
  have he : v (f x) = f.rangeRestrict x := DFunLike.congr_fun hv (f.rangeRestrict x)
  change f (u (v (f x))) = f x
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hu (f.rangeRestrict x))

omit [FiniteDimensional ℂ Z] in
/-- A projection that is injective on the differential image of the parametrization
has a holomorphic inverse germ along the fixed point set. -/
theorem compress_germ {g : V → Z} {f : Z → V} {p : V}
    (hg : AnalyticAt ℂ g p) (hf : AnalyticAt ℂ f (g p)) (hp : f (g p) = p) :
    ∃ (L : V →L[ℂ] Z) (r : Z → V), AnalyticAt ℂ r (L p) ∧
      ∀ᶠ z in 𝓝 p, f (g z) = z → r (L z) = z := by
  let D := fderiv ℂ f (g p)
  obtain ⟨L,hL⟩ := generalized_inverse D
  let F := f ∘ g
  let T := fun z => z - F z + D (L (F z))
  have ht : AnalyticAt ℂ F p := hf.comp hg
  have ha : AnalyticAt ℂ T p := (analyticAt_id.sub ht).add ((D.analyticAt _).comp
    ((L.analyticAt _).comp ht))
  have hd := hf.differentiableAt.hasFDerivAt.comp p hg.differentiableAt.hasFDerivAt
  have hh := ((hasFDerivAt_id p).sub hd).add (D.hasFDerivAt.comp p (L.hasFDerivAt.comp p hd))
  have he : fderiv ℂ T p = ContinuousLinearMap.id ℂ V := by
    refine hh.fderiv.trans ?_
    ext v
    change v - D (fderiv ℂ g p v) + D (L (D (fderiv ℂ g p v))) = v
    rw [hL,sub_add_cancel]
  obtain ⟨r,hr,hr'⟩ := inverse_germ ha (by rw [he]; exact Function.injective_id)
  have hT (z : V) (hz : f (g z) = z) : T z = D (L z) := by
    simp only [T,F,Function.comp_apply,hz,sub_self,zero_add]
  refine ⟨L,r ∘ D,hr.comp_of_eq (D.analyticAt _) (hT p hp).symm,?_⟩
  filter_upwards [hr'] with z hz e
  exact (congrArg r (hT z e).symm).trans hz

end

theorem EmbeddingDimensionLE.global (D : EmbeddingDimensionLE A d) (H : IsStein A) :
    LocalDimensionLE A d := by
  intro p
  obtain ⟨W,hp,b,hb⟩ := D p
  obtain ⟨I,fi,s,U,hu,hs⟩ := H.coordinates p
  choose f hf he using fun i => hb ⊤ trivial (s i)
  choose g hg hg' using fun k => hs.repr p hu W hp (b k)
  let F := fun z i => f i z
  let G := fun z k => g k z
  have hG : AnalyticAt ℂ G (A.tuple s p) := AnalyticAt.pi hg
  have hF : AnalyticAt ℂ F (G (A.tuple s p)) := by
    have h : (fun k => A.ev ⟨p,hp⟩ (b k)) = G (A.tuple s p) :=
      funext fun k => (hg' k).self_of_nhds hp
    rw [← h]
    exact AnalyticAt.pi hf
  have heq : ∀ᶠ x in 𝓝 p, F (G (A.tuple s x)) = A.tuple s x := by
    filter_upwards [W.isOpen.mem_nhds hp,eventually_all.mpr he,eventually_all.mpr hg']
      with x hx h1 h2
    exact funext fun i => ((h1 i hx trivial).trans
      (congrArg (f i) (funext fun k => h2 k hx))).symm
  obtain ⟨L,r,hr,hr'⟩ := compress_germ hG hF heq.self_of_nhds
  choose t ht using fun i => H.calculus s ⊤ (fun z => L z i)
    (fun _ _ => ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (L.analyticAt _))
  have e (x : X) : L (A.tuple s x) = A.tuple t x :=
    funext fun i => (ht i ⟨x,trivial⟩).symm
  rw [e] at hr
  have hU : ∀ᶠ x in 𝓝 p, x ∈ U := U.isOpen.mem_nhds hu
  obtain ⟨T,hT,ho,hx⟩ := mem_nhds_iff.mp (hU.and (heq.and
    ((((A.tuple_cont s).tendsto p).eventually hr').and
      (((A.tuple_cont t).tendsto p).eventually hr.eventually_analyticAt))))
  let Y : Opens X := ⟨T,ho⟩
  have j : Y ≤ U := fun _ hy => (hT hy).1
  refine ⟨Fin d,inferInstance,t,Y,hx,(hs.restrict j).change (g := L) (r := r)
    (fun _ _ => L.analyticAt _) (fun _ hy => (hT hy).2.2.2) (fun x _ => e x) ?_,by simp⟩
  intro y hy
  rw [← e]
  exact (hT hy).2.2.1 (hT hy).2.1

theorem IsStein.closed_embedding [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) (D : EmbeddingDimensionLE A d) :
    ∃ t : Fin (6*d+3) → A.Global, Topology.IsClosedEmbedding (A.tuple t) ∧
      A.Coordinates t ⊤ ∧ (∀ z, Second.AnalyticSetAt (range (A.tuple t)) z) ∧
      ∀ a : A.Global, ∃ g : (Fin (6*d+3) → ℂ) → ℂ,
        AnalyticOnNhd ℂ g univ ∧ ∀ x, g (A.tuple t x) = A.val a x :=
  H.embedding_entire (D.global H)

end Oka.Stein
