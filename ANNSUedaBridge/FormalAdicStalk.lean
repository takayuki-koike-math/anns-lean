module

public import ANNSUedaBridge.FormalAdicEquiv

/-! # ANNS IV.2.18. The projection kernel on a stalk using a basis of opens with uniform lifts -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

/-- Extension of the ideal from the ambient analytic local ring. -/
def extended (J : DefiningIdeal R) (p : J.base) : Ideal (Stalk J p) :=
  (J.atPoint p.val).map (Model.entry J p)

theorem extended_le (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    extended J p ^ (n+1) ≤ RingHom.ker (reduction J p n) := by
  rw [extended, ← Ideal.map_pow]
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker, reduction_entry]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

namespace OpenTower

def Basis (J : DefiningIdeal R) : Prop :=
  ∀ (x : R.space) (A : Opens R.space), x ∈ A →
    ∃ B : Opens R.space, x ∈ B ∧ B ≤ A ∧ Good J B

theorem Basis.inside (h : Basis J) (p : J.base) {W : Opens J.base} (hp : p ∈ W) :
    ∃ B : Opens R.space, p.val ∈ B ∧ J.pre B ≤ W ∧ Good J B := by
  obtain ⟨A,rfl⟩ := J.pre_surjective W
  obtain ⟨B,b,i,g⟩ := h p.val A hp
  exact ⟨B,b,fun _ hy => i hy,g⟩

theorem Good.germ_mem (g : Good J B) (hp : p.val ∈ B) (s : Model.Sec J (J.pre B))
    (e : project J n (J.pre B) s = 0) :
    (Model.presheaf J J.support).germ (J.pre B) p hp s ∈ extended J p ^ (n+1) := by
  let t := ((Model.presheaf J J.support).germ (J.pre B) p hp).hom
  have k : s ∈ RingHom.ker (project J n (J.pre B)) := e
  rw [g.kernel] at k
  have he := Ideal.mem_map_of_mem t k
  have c : t.comp (Model.restrictAnalytic J J.support B) =
      (Model.entry J p).comp (germAt R hp) :=
    RingHom.ext fun a => (Model.entry_germ J p hp a).symm
  rw [Ideal.map_map, c, ← Ideal.map_map] at he
  unfold extended
  rw [← Ideal.map_pow]
  exact (Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun _ ht =>
    Tower.push_mem (respects J B hp) ht)) he

theorem Basis.kernel (h : Basis J) (p : J.base) (n : ℕ) :
    RingHom.ker (reduction J p n) = extended J p ^ (n+1) := by
  refine le_antisymm ?_ (extended_le J p n)
  intro a ha
  obtain ⟨W,hp,s,rfl⟩ := (Model.presheaf J J.support).exists_germ_eq a
  rw [RingHom.mem_ker,reduction_formula,Model.value_germ] at ha
  have hn := locally_equal (U:=W) (V:=W) (truncate J n W s) (0 : JetStage.Sec J n W)
    p hp hp ha
  obtain ⟨L,v,o,u⟩ := eventually_nhds_iff.mp hn
  obtain ⟨B,b,i,g⟩ := h.inside p (W:=W ⊓ ⟨L,o⟩) ⟨hp,u⟩
  let j : J.pre B ⟶ W := homOfLE (i.trans inf_le_left)
  have e : project J n (J.pre B) (Model.restrict J j s) = 0 :=
    project_zero_iff.mpr fun q => v q.val (i q.property).2 (j.le q.property) (j.le q.property)
  have t := g.germ_mem (p:=p) b (Model.restrict J j s) e
  exact (Model.presheaf J J.support).germ_res_apply j p b s ▸ t

end OpenTower

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
