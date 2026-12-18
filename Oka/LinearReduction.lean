module

public import Oka.ShortLinear

/-! Reduction modulo an endomorphism of a short exact sequence of vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LinearReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [Module ℂ A] [Module ℂ B] [Module ℂ C]
variable {f : A →ₗ[ℂ] B} {g : B →ₗ[ℂ] C}
variable {x : A →ₗ[ℂ] A} {y : B →ₗ[ℂ] B} {z : C →ₗ[ℂ] C}
variable (h : ShortLinear f g) (hf : ∀ a, f (x a) = y (f a)) (hg : ∀ b, g (y b) = z (g b))


abbrev Red (x : A →ₗ[ℂ] A) := A ⧸ x.range

def modMap (hf : ∀ a, f (x a) = y (f a)) : Red x →ₗ[ℂ] Red y :=
  x.range.mapQ y.range f (by
    rintro _ ⟨a,rfl⟩
    exact ⟨f a,(hf a).symm⟩)

theorem at_mk (a : A) : modMap hf (x.range.mkQ a) = y.range.mkQ (f a) := rfl

include h

theorem onto_mod : Function.Surjective (modMap hg) := by
  intro c
  obtain ⟨a,rfl⟩ := z.range.mkQ_surjective c
  obtain ⟨b,rfl⟩ := h.onto a
  exact ⟨_,at_mk hg b⟩

theorem exact_mod : Function.Exact (modMap hf) (modMap hg) := by
  intro b
  constructor
  · obtain ⟨b,rfl⟩ := y.range.mkQ_surjective b
    rw [at_mk]
    intro he
    obtain ⟨c,hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
    obtain ⟨d,rfl⟩ := h.onto c
    obtain ⟨a,ha⟩ := (h.exact (b-y d)).mp (by rw [map_sub,hg,hc,sub_self])
    refine ⟨x.range.mkQ a,?_⟩
    rw [at_mk,ha,map_sub,show y.range.mkQ (y d) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨d,rfl⟩,sub_zero]
  · rintro ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := x.range.mkQ_surjective a
    rw [at_mk,at_mk,(h.exact _).mpr ⟨a,rfl⟩,map_zero]

include hg in
theorem lift :
    ∃ (d : z.ker →ₗ[ℂ] B) (l : z.ker →ₗ[ℂ] A),
      (∀ v : z.ker, g (d v) = v) ∧ (∀ v, f (l v) = y (d v)) := by
  obtain ⟨r,hr⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.onto)
  obtain ⟨m,hm⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.inj)
  let d := r.comp z.ker.subtype
  have hd (v : z.ker) : g (d v) = v := DFunLike.congr_fun hr v.val
  refine ⟨d,m.comp (y.comp d),hd,?_⟩
  intro v
  obtain ⟨a,ha⟩ := (h.exact (y (d v))).mp (by rw [hg,hd]; exact v.property)
  change f (m (y (d v))) = y (d v)
  rw [← ha,show m (f a) = a from DFunLike.congr_fun hm a]


include hg in
theorem snake (hy : Function.Injective y) :
    ∃ δ : z.ker →ₗ[ℂ] Red x, Function.Injective δ ∧ Function.Exact δ (modMap hf) := by
  obtain ⟨d,l,hd,hl⟩ := lift h hg
  refine ⟨x.range.mkQ.comp l,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show x.range.mkQ (l v) = 0 from hv)
    have he : f a = d v := hy (by rw [← hf,ha,hl])
    apply Subtype.ext
    rw [← hd,← he,(h.exact _).mpr ⟨a,rfl⟩]
    rfl
  intro a
  constructor
  · obtain ⟨a,rfl⟩ := x.range.mkQ_surjective a
    rw [at_mk]
    intro he
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
    let v : z.ker := ⟨g b,by
      change z (g b) = 0
      rw [← hg,hb]
      exact (h.exact _).mpr ⟨a,rfl⟩⟩
    obtain ⟨t,ht⟩ := (h.exact (d v - b)).mp (by rw [map_sub,hd]; exact sub_self _)
    refine ⟨v,(Submodule.Quotient.eq _).mpr ⟨t,h.inj ?_⟩⟩
    rw [hf,ht,map_sub,map_sub,hl,hb]
  · rintro ⟨v,rfl⟩
    rw [LinearMap.comp_apply,at_mk,hl]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

include hf hg in
theorem index (hy : Function.Injective y)
    [FiniteDimensional ℂ (Red x)] [FiniteDimensional ℂ (Red y)] :
    FiniteDimensional ℂ z.ker ∧
      Module.finrank ℂ (Red y) + Module.finrank ℂ z.ker =
      Module.finrank ℂ (Red x) + Module.finrank ℂ (Red z) := by
  obtain ⟨δ,hi,he⟩ := snake h hf hg hy
  refine ⟨Module.Finite.of_injective δ hi,?_⟩
  have hl := (modMap hf).finrank_range_add_finrank_ker
  have hr := (modMap hg).finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq,LinearMap.finrank_range_of_inj hi] at hl
  rw [(exact_mod h hf hg).linearMap_ker_eq,LinearMap.range_eq_top.mpr (onto_mod h hg),
    finrank_top] at hr
  omega

end Oka.Grauert.LinearReduction
