module

public import ANNS.ChapterIII.SurfaceNormalization

/-! # ANNS III.2.141. Detection on the strictly increasing faces of the nerve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

@[ext] structure Face (U : ι → Set X) where
  a : ι
  b : ι
  c : ι
  ab : a < b
  bc : b < c
  common : ∃ x,x ∈ U a ∧ x ∈ U b ∧ x ∈ U c

instance [Finite ι] : Finite (Face U) :=
  Finite.of_injective (fun t => (t.a,t.b,t.c)) fun _ _ h => by
    simp only [Prod.mk.injEq] at h
    exact Face.ext h.1 h.2.1 h.2.2

instance [Finite ι] : Fintype (Face U) := Fintype.ofFinite _

def evaluate (U : ι → Set X) : C U 2 →ₗ[ℤ] (Face U → ℤ) where
  toFun a t := value a t.a t.b t.c
  map_add' a b := by
    funext t
    obtain ⟨x,hi,hj,hk⟩ := t.common
    simp only [Pi.add_apply,value_def _ hi hj hk]
  map_smul' z a := by
    funext t
    obtain ⟨x,hi,hj,hk⟩ := t.common
    simp only [RingHom.id_apply,Pi.smul_apply,value_def _ hi hj hk]

theorem trivial (a : Z U) (ha : evaluate U a.val = 0) : (normalized a).val = 0 := by
  have ord {x : X} {i j k : ι} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k)
      (e : i ≤ j) (f : j ≤ k) : value (normalized a).val i j k = 0 := by
    rcases e.eq_or_lt with rfl|u
    · exact adjacent_left a hj hk
    rcases f.eq_or_lt with rfl|v
    · exact adjacent_right a hi hj
    rw [increasing a hi hj hk u v]
    exact congrFun ha ⟨i,j,k,u,v,x,hi,hj,hk⟩
  have first {x : X} {i j k : ι} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k)
      (e : i ≤ j) (f : i ≤ k) : value (normalized a).val i j k = 0 := by
    rcases le_total j k with hjk|hkj
    · exact ord hi hj hk e hjk
    rw [swap_right a hi hj hk,ord hi hk hj f hkj,neg_zero]
  have left {x : X} {i j k : ι} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k)
      (e : i ≤ j) : value (normalized a).val i j k = 0 := by
    rcases le_total i k with h|h
    · exact first hi hj hk e h
    rw [swap_right a hi hj hk,swap_left a hi hk hj,ord hk hi hj h e,neg_zero,neg_zero]
  funext t
  obtain ⟨x,hx⟩ := t.property
  rw [← value_eq (normalized a).val t]
  rcases le_total (t.val 0) (t.val 1) with e|e
  · exact left (hx 0) (hx 1) (hx 2) e
  rw [swap_left a (hx 0) (hx 1) (hx 2),left (hx 1) (hx 0) (hx 2) e,neg_zero]
  rfl

theorem exact_of_faces (a : Z U) (v : C U 1) (h : evaluate U a.val = evaluate U (δ U 1 v)) :
    ∃ w : C U 1,δ U 1 w = a.val := by
  let u : Z U := ⟨a.val - δ U 1 v,LinearMap.mem_ker.mpr (by
    rw [map_sub,LinearMap.mem_ker.mp a.property,coboundary_coboundary,sub_self])⟩
  have hu : evaluate U u.val = 0 := (map_sub (evaluate U) _ _).trans (sub_eq_zero.mpr h)
  have he : u.val - δ U 1 (edges U (correction u)) = 0 := trivial u hu
  exact ⟨edges U (correction u) + v,by
    rw [map_add,← sub_eq_zero.mp he]
    exact sub_add_cancel _ _⟩

end ANNS.ChapterIII.SurfaceDegree