module

public import Oka.PerfectReduction

/-! The obstruction to lifting an augmented cycle modulo one more parameter is an augmented cycle in the next degree. A solution there corrects both representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}

variable {e : Arrow C E}

theorem Reduction.adjust (a : Reduction P t e) (g : Step P G H) (k : Kills P H)
    {x : C.X j} {v : J → R} {z : C.X (j+1)} {b : K → R}
    (hx : C.d j x - G.lift v = t • z) (hb : Inside P (G.out v - t • b)) :
    ∃ (y : C.X j) (c : J → R),
      C.d j (x - t • y) = G.lift (v + t • c) ∧ Inside P (G.out (v + t • c)) := by
  obtain ⟨l,r⟩ := a.obstruction g k hx hb
  obtain ⟨c,y,hz,hc⟩ := g.solve _ _ l r
  change z = C.d j y + G.lift c at hz
  refine ⟨y,c,?_,?_⟩
  · rw [map_sub,map_smul,sub_eq_iff_eq_add.mp hx,hz,smul_add,map_add,map_smul]
    abel
  · rw [map_add,map_smul,show G.out v + t • G.out c =
        G.out v - t • b - t • (-b - G.out c) by rw [smul_sub,smul_neg]; abel]
    exact hb.sub (fun i => P.mul_mem_left _ (hc i))

theorem Reduction.correct (a : Reduction P t e) (g : Step P G H) (k : Kills P H)
    {x : E.X j} {v : J → R}
    (hx : E.d j x = (G.push e).lift v)
    (hv : Inside (P ⊔ Ideal.span {t}) (G.out v)) :
    ∃ (y : C.X j) (w : J → R), e.apply j y = x ∧ Inside (P ⊔ Ideal.span {t}) (v-w) ∧
      C.d j y = G.lift w ∧ Inside P (G.out w) := by
  obtain ⟨p,rfl⟩ := a.onto j x
  have h : e.apply (j+1) (C.d j p - G.lift v) = 0 := by
    rw [map_sub,e.comm,hx]
    exact sub_self _
  obtain ⟨z,hz⟩ := (a.kernel _ _).mp h
  obtain ⟨b,hb⟩ := hv.split
  obtain ⟨y,c,s,m⟩ := a.adjust g k hz hb
  refine ⟨p - t • y,v + t • c,by rw [map_sub,a.zero,sub_zero],?_,s,m⟩
  rw [show v - (v + t • c) = -(t • c) by abel]
  exact ((Inside.multiple (show t ∈ Ideal.span {t} from
    Ideal.subset_span (mem_singleton _)) c).neg).mono le_sup_right
end Oka.Grauert.Perfect
