module

public import Oka.ClassChangeRow

/-! The comparison on classes is onto exactly when the outgoing matrix lifts relations modulo the ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}
variable {k T U : Type} [Field k] [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]
variable {c : k →+* R} {D : Classes C j c T} {W : Classes E j c U}
variable {e : Arrow C E} {f : T →ₗ[k] U}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}

def Induces (e : Arrow C E) (D : Classes C j c T) (W : Classes E j c U)
    (f : T →ₗ[k] U) : Prop :=
  ∀ (x : (C.d (j+1)).ker) (y : (E.d (j+1)).ker), e.apply (j+1) x.val = y.val →
    f (D.cl x) = W.cl y

theorem Induces.value (u : Induces e D W f) (r : Ready ⊥ C (j+1) G)
    (v : Ready P E (j+1) (G.push e)) (x : J → R) (h : Inside ⊥ (G.out x)) :
    f (r.value D x h) = v.value W x (h.mono bot_le) :=
  u _ _ rfl

theorem Ready.onto_iff (r : Ready ⊥ C (j+1) G) (a : Modulo P e) (h : TermFlat C)
    (u : Induces e D W f) :
    Function.Surjective f ↔ KernelLift P G.out := by
  have v := a.ready h r
  constructor
  · intro t x hx
    obtain ⟨z,hz⟩ := t (v.value W x hx)
    obtain ⟨y,hy,rfl⟩ := r.onto D z
    rw [u.value r v,eq_comm,Ready.value,Ready.value,← sub_eq_zero,← map_sub,W.exact] at hz
    obtain ⟨w,hw⟩ := hz
    change E.d j w = (G.push e).lift x - (G.push e).lift y at hw
    rw [← map_sub] at hw
    have hp : Inside P (G.out (x-y)) := by rw [map_sub,Inside.bottom.mp hy,sub_zero]; exact hx
    obtain ⟨_,b,_,hb,_,hb'⟩ := a.correct h r hw hp
    exact ⟨y+b,by rw [map_add,Inside.bottom.mp hy,Inside.bottom.mp hb',zero_add],
      by rw [← sub_sub]; exact hb⟩
  · intro t z
    obtain ⟨x,hx,rfl⟩ := v.onto W z
    obtain ⟨y,hy,he⟩ := t x hx
    refine ⟨r.value D y (Inside.bottom.mpr hy),?_⟩
    rw [u.value r v,eq_comm]
    apply congrArg W.cl
    apply Subtype.ext
    exact v.kills.eq he

theorem Presents.onto_iff (m : Presents C j ⊥ A B) (a : Modulo P e) (h : TermFlat C)
    (u : Induces e D W f) :
    Function.Surjective f ↔ KernelLift P B := by
  obtain ⟨_,G,_,rfl,_,r⟩ := m
  exact r.onto_iff a h u
end Oka.Grauert.Perfect
