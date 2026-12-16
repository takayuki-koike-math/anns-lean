module

public import Oka.GrauertClasses

/-! One step down a bounded complex. Retain the relations in the next degree when
choosing generators, so the kernel of the final presentation can also be computed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
variable {A B D : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D}
variable {E : SheafOfModules.{0} R} {e : E ⟶ A}



/-- The good open sets may, for example, be the polydiscs in a coordinate system. -/
structure Tests (U : Opens Y) where
  good : Opens Y → Prop
  small : ∀ {V : Opens Y}, V ≤ U → ∀ p ∈ V,
    ∃ W : Opens Y, W ≤ V ∧ p ∈ W ∧ good W

structure Columns (M : SheafOfModules.{0} R) (U : Opens Y) (J : Type) where
  I : Type
  finite : Fintype I
  s : I → Sec M U
  m : I → Row R J U

instance (P : Columns M U J) : Fintype P.I := P.finite

def Closed (d : B ⟶ D) (P : Columns D U J) (i : V ≤ U)
    (x : Sec B V) (a : Row R P.I V) : Prop :=
  action d V x = lin P.s i a ∧ mix P.m i a = 0

def Frames (good : Opens Y → Prop) (b : A ⟶ B) (d : B ⟶ D)
    (P : Columns D U J) (i : V ≤ U) (Q : Columns B V P.I) : Prop :=
  (∀ l, Closed d P i (Q.s l) (Q.m l)) ∧
    ∀ {W : Opens Y} (k : W ≤ V), good W → ∀ x a, Closed d P (k.trans i) x a →
      ∃ (c : Row R Q.I W) (y : Sec A W),
        x = action b W y + lin Q.s k c ∧ a = mix Q.m k c

variable {P : Columns D U J} {Q : Columns B V P.I} {i : V ≤ U} {good : Opens Y → Prop}

theorem closed_lin (h : ∀ l, Closed d P i (Q.s l) (Q.m l))
    (k : W ≤ V) (a : Row R Q.I W) :
    Closed d P (k.trans i) (lin Q.s k a) (mix Q.m k a) := by
  constructor
  · rw [lin_act,lin_mix _ _ i]
    exact congrArg (fun t => lin t k a) (funext fun l => (h l).1)
  · rw [mix_mix _ _ i]
    have eq : (fun l => mix P.m i (Q.m l)) = 0 := funext fun l => (h l).2
    rw [eq]
    funext x
    simp [mix]

theorem cycle_lin (h : ∀ l, Closed d P i (Q.s l) (Q.m l))
    (k : W ≤ V) (a : Row R Q.I W) (ha : mix Q.m k a = 0) :
    action d W (lin Q.s k a) = 0 := by
  rw [(closed_lin h k a).1,ha]
  simp [lin]

theorem closed_cut {x : Sec B V} {a : Row R P.I V} (h : Closed d P i x a)
    (k : W ≤ V) : Closed d P (k.trans i) (rst B k x) (cut k a) := by
  constructor
  · rw [action_res,h.1,lin_cut]
  · rw [← mix_cut _ i,h.2]
    funext l
    simp [cut]

theorem mix_res (g : I → Row R J U) [Fintype I] (i : V ≤ U) (k : W ≤ V)
    (a : Row R I W) :
    mix (fun l => cut i (g l)) k a = mix g (k.trans i) a := by
  funext l
  simp only [mix,cut,Transfer.rr]

theorem local_lifts (b : A ⟶ B) (x : Sec B V)
    (h : ∀ p ∈ V, ∃ (W : Opens Y) (i : W ≤ V), p ∈ W ∧ lifts b (rst B i x)) :
    lifts b x := by
  intro p hp
  obtain ⟨W,i,hw,t⟩ := h p hp
  obtain ⟨T,j,ht,y,hy⟩ := t p hw
  exact ⟨T,j.trans i,ht,y,by rw [hy,rst_rst]⟩

/-- Two consecutive steps suffice in a given degree. In degree zero the
last step computes relations without requiring a negative term. -/
def windowOfSteps {D₀ : Opens Y} (basis : Tests D₀) (H : Model b d M D₀)
    (hU : U ≤ D₀) (F : Frames basis.good b d P i Q)
    {j : W ≤ V} {Z : Columns A W Q.I} (G : Frames basis.good e b Q j Z) :
    Window M W where
  I := Q.I
  J := P.I
  L := Z.I
  fI := Q.finite
  fJ := P.finite
  fL := Z.finite
  out l := cut j (Q.m l)
  prev := Z.m
  repr k a ha := H.cl (k.trans (j.trans (i.trans hU))) (lin Q.s (k.trans j) a)
    (cycle_lin F.1 _ _ ((mix_res _ _ _ _).symm.trans ha))
  onto := by
    intro T k s p hp
    obtain ⟨L,l,hl,x,hx,he⟩ := H.onto (k.trans (j.trans (i.trans hU))) s p hp
    obtain ⟨N,r,hr,hn⟩ := basis.small (l.trans (k.trans (j.trans (i.trans hU)))) p hl
    let z := rst B r x
    let w := r.trans (l.trans (k.trans j))
    have hz : action d N z = 0 := by rw [show z = _ from rfl,action_res,hx,rst_zero]
    have hc : Closed d P (w.trans i) z 0 := ⟨by rw [hz]; simp [lin],mix_zero _ _⟩
    obtain ⟨a,y,hy,ha⟩ := F.2 w hn z 0 hc
    refine ⟨N,r.trans l,hr,a,by rw [mix_res]; exact ha.symm,?_⟩
    have eq : lin Q.s w a - z ∈ Set.range (action b N) :=
      ⟨-y,by rw [map_neg,hy]; abel⟩
    rw [H.boundary _ _ z _ hz eq]
    unfold z
    rw [H.res (l.trans (k.trans (j.trans (i.trans hU)))) _ _ hx,he,rst_rst]
  cut_repr := by
    intro T L k l a ha
    have hd : mix (fun t => cut j (Q.m t)) (l.trans k) (cut l a) = 0 := by
      rw [← mix_cut _ k,ha]
      funext t
      simp [cut]
    refine ⟨hd,?_⟩
    rw [← H.res _ _ _ _ (by rw [action_res,cycle_lin F.1 _ _ ((mix_res _ _ _ _).symm.trans ha),rst_zero])]
    congr 1
    rw [lin_cut]
  linear := by
    intro T L K fK k g hg l a
    let t (x : K) := lin Q.s (k.trans j) (g x)
    have ht (x : K) : action d T (t x) = 0 :=
      cycle_lin F.1 _ _ ((mix_res _ _ _ _).symm.trans (hg x))
    have hd : mix (fun t => cut j (Q.m t)) (l.trans k) (mix g l a) = 0 := by
      rw [mix_mix _ _ k,show (fun x => mix (fun t => cut j (Q.m t)) k (g x)) = 0 from funext hg]
      funext x
      simp [mix]
    refine ⟨hd,?_⟩
    have he : action d L (lin t l a) = 0 := by
      rw [lin_act,show (fun x => action d T (t x)) = 0 from funext ht]
      simp [lin]
    refine Eq.trans ?_ (H.sum (k.trans (j.trans (i.trans hU))) t ht l a he)
    congr 1
    exact lin_mix g Q.s (k.trans j) l a
  exact := by
    intro T k a ha
    have ha' : mix Q.m (k.trans j) a = 0 := (mix_res _ _ _ _).symm.trans ha
    rw [H.exact]
    constructor
    · intro hx p hp
      obtain ⟨L,l,hl,y,hy⟩ := hx p hp
      obtain ⟨N,r,hr,hn⟩ := basis.small (l.trans (k.trans (j.trans (i.trans hU)))) p hl
      have hc : Closed b Q (l.trans (k.trans j)) y (cut l a) := by
        constructor
        · rw [hy,lin_cut]
        · rw [← mix_cut _ (k.trans j),ha']
          funext t
          simp [cut]
      obtain ⟨c,z,_,he⟩ := G.2 (r.trans (l.trans k)) hn _ _ (closed_cut hc r)
      exact ⟨N,r.trans l,hr,c,by rw [← cut_cut]; exact he⟩
    · intro hx p hp
      obtain ⟨L,l,hl,c,hc⟩ := hx p hp
      refine ⟨L,l,hl,lin Z.s (l.trans k) c,?_⟩
      rw [(closed_lin G.1 _ _).1,lin_cut,hc]

end Oka.Grauert
