module

public import Oka.FibreTensorRows

/-! A linear map between parameter modules induces a unique arrow of the realized sheaf tensors if the first parameter module is finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct

variable {D : Action R F q} {u : E → (F ⟶ G)} {w : E' → (F ⟶ L)}

theorem Stalks.induce [Module.Finite R E] (t : Stalks D u) (s : Stalks D w)
    (l : E →ₗ[R] E') : ∃! a : G ⟶ L, ∀ y, u y ≫ a = w (l y) := by
  obtain ⟨n,p,hp⟩ := present R E
  let j := columns n D.scalar
  have r : Stalks D j := columns_stalks n D.scalar_stalks
  obtain ⟨a,ha⟩ := t.by_row p
  obtain ⟨b,hb⟩ := s.by_row (l.comp p)
  have : Epi a := r.epi t p a ha hp
  have k : ∀ x : Z, ∀ v : AbPoint.V x (copies F n),
      AbPoint.map x a v = 0 → AbPoint.map x b v = 0 := by
    intro x v hv
    obtain ⟨e,he⟩ := r x
    obtain ⟨g,hg⟩ := t x
    obtain ⟨m,hm⟩ := s x
    obtain ⟨v,rfl⟩ := e.surjective v
    have z : p.rTensor (D.stalk x).A v = 0 :=
      g.injective (by rw [through (D.stalk x) p a ha e g he hg,apply_stalk,hv,map_zero])
    rw [← apply_stalk,← through (D.stalk x) (l.comp p) b hb e m he hm,
      LinearMap.rTensor_comp,LinearMap.comp_apply,z,map_zero,map_zero]
  refine ⟨AbPoint.descend a b k,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    rw [← ha,Category.assoc,AbPoint.desc_comm,hb,LinearMap.comp_apply]
  · intro c hc
    apply (cancel_epi a).mp
    rw [AbPoint.desc_comm]
    apply r.hom_ext
    intro y
    unfold j
    rw [← Category.assoc,ha,hc,hb,LinearMap.comp_apply]

def arrow [Module.Finite R E] (t : Stalks D u) (s : Stalks D w) (l : E →ₗ[R] E') : G ⟶ L :=
  (t.induce s l).exists.choose

theorem arrow_comm [Module.Finite R E] (t : Stalks D u) (s : Stalks D w) (l : E →ₗ[R] E') (y : E) :
    u y ≫ arrow t s l = w (l y) :=
  (t.induce s l).exists.choose_spec y
end Oka.Grauert.FibreTensor
