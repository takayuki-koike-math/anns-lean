module

public import Oka.GrauertOpenMapping

/-! A restriction represented by a null sequence after a surjective change of
source. The head is a finite coordinate projection on series, independent of
the differential of the complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Series
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A E B F L : Type} [Ring A] [AddCommGroup E] [AddCommGroup B]
  [AddCommGroup F] [AddCommGroup L]


/-- The metric on the domain of the comparison need not come from a norm. -/
structure CompleteMetric (E : Type) [AddCommGroup E] where
  metric : MetricSpace E
  iso : IsIsometricVAdd E E
  complete : CompleteSpace E
  separable : TopologicalSpace.SeparableSpace E

def CompleteMetric.null (d : CompleteMetric E) (x : ℕ → E) :=
  let _ := d.metric
  Tendsto x atTop (𝓝 0)

structure Source (b : B →+ F) (r : E →+ F) where
  L : Type
  group : AddCommGroup L
  p : L →+ E
  onto : Function.Surjective p
  domain : CompleteMetric (B × L)
  target : CompleteMetric F
  continuous :
    let _ := domain.metric
    let _ := target.metric
    Continuous (fun w : B × L => b w.1 + r (p w.2))

attribute [instance] Source.group

theorem Source.lift {b : B →+ F} {r : E →+ F} (D : Source b r)
    (h : ∀ y, ∃ a x, y = b a + r x)
    (t : ℕ → F) (ht : D.target.null t) :
    ∃ w : ℕ → B × D.L, D.domain.null w ∧ ∀ i, b (w i).1 + r (D.p (w i).2) = t i := by
  let _ := D.group
  let _ := D.domain.metric
  let _ := D.domain.iso
  let _ := D.domain.complete
  let _ := D.domain.separable
  let _ := D.target.metric
  let _ := D.target.iso
  let _ := D.target.complete
  let f : B × D.L →+ F := {
    toFun := fun w => b w.1 + r (D.p w.2)
    map_zero' := by simp
    map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a,x,he⟩ := h y
    obtain ⟨z,rfl⟩ := D.onto x
    exact ⟨(a,z),he.symm⟩
  exact lift_null f hf D.continuous ht

variable [Module A F]

/-- A space of scalar sequences. The complete normed spaces can represent
the uniform norms on a compact exhaustion. -/
structure Coefficients (A : Type) [Ring A] where
  G : Type
  grp : AddCommGroup G
  top : TopologicalSpace G
  haus : @T2Space G top
  add : @IsTopologicalAddGroup G top grp.toAddGroup
  ι : Type
  T : ι → Type
  ng : ∀ i, NormedAddCommGroup (T i)
  complete : ∀ i, CompleteSpace (T i)
  j : G →+ ∀ i, T i
  embedding : Topology.IsClosedEmbedding j
  coeff : ℕ → G →+ A
  trunc : ℕ → G →+ G
  cont : ∀ n, Continuous (trunc n)
  proj : ∀ k z i, coeff i (trunc k z) = if i < k then coeff i z else 0

attribute [instance] Coefficients.grp

/-- The tail estimate is on the auxiliary coefficient space. All lift data
are infinite series. No finite spanning set is an input. -/
structure Expansion (A : Type) [Ring A] [Module A F] (t x : ℕ → F)
    (rate : ℕ → ℝ) where
  C : Coefficients A
  metric : MetricSpace F
  add : IsTopologicalAddGroup F
  eval : C.G →+ F
  u : C.G →+ C.G
  cont : @Continuous _ _ C.top C.top u
  atom : ∀ z, HasSum (fun i => C.coeff i z • t i) (eval z)
  image : ∀ z, HasSum (fun i => C.coeff i z • x i) (eval (u z))
  estimate :
    let _ := C.grp
    let _ := C.ng
    ∀ n i z, ‖C.j (u z - C.trunc n (u z)) i‖ ≤ rate n * ‖C.j z i‖

variable {t x : ℕ → F} {rate : ℕ → ℝ}

/-- Summing a sequence in the domain of the boundary map. -/
def Expansion.sums (P : Expansion A t x rate) (b : B →+ F) (y : ℕ → F) : Prop :=
  let _ := P.metric
  ∀ z, ∃ v, HasSum (fun i => P.C.coeff i z • y i) (b v)

def Expansion.reaches (P : Expansion A t x rate) (r : E →+ F) : Prop :=
  ∀ a, ∃ z, P.eval z = r a

theorem Expansion.approximate (P : Expansion A t x rate) {b : B →+ F} {r : E →+ F}
    (h : P.reaches r) (y : ℕ → F) (he : ∀ i, y i + x i = t i)
    (hs : P.sums b y) (k : ℕ) (hk : rate k < 1) (h₀ : 0 ≤ rate k) :
    ∃ Q : Perturbation A b (fun i : Fin k => t i), ∀ a, ∃ z, Q.π z = r a := by
  let _ := P.metric
  let _ := P.add
  let _ := P.C.grp
  let _ := P.C.top
  let _ := P.C.ng
  let v := P.u - (P.C.trunc k).comp P.u
  have lift (z) : ∃ a, P.eval z - P.eval (P.u z) = b a := by
    obtain ⟨a,ha⟩ := hs z
    refine ⟨a,HasSum.unique ((P.atom z).sub (P.image z)) ?_⟩
    convert ha using 1
    funext i
    rw [← smul_sub,← he,add_sub_cancel_right]
  have head (z) : ∃ a : Fin k → A, P.eval (P.u z - v z) = ∑ i, a i • t i := by
    refine ⟨fun i => P.C.coeff i (P.u z),?_⟩
    change P.eval (P.u z - (P.u z - P.C.trunc k (P.u z))) = _
    rw [sub_sub_cancel,Fin.sum_univ_eq_sum_range (fun i => P.C.coeff i (P.u z) • t i)]
    apply HasSum.unique (P.atom _)
    have e : HasSum (fun i => P.C.coeff i (P.C.trunc k (P.u z)) • t i)
        (∑ i ∈ Finset.range k, P.C.coeff i (P.C.trunc k (P.u z)) • t i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range k) (fun i hi => by
        simp only [Finset.mem_range] at hi
        simp [P.C.proj,hi])
    convert e using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.C.proj,ite_eq_left (Finset.mem_range.mp hi)]
  refine ⟨⟨P.C.G,P.C.grp,P.C.top,P.C.haus,P.C.add,P.C.ι,P.C.T,P.C.ng,P.C.complete,
    P.C.j,P.C.embedding,P.eval,P.u,v,lift,head,?_,fun i => ⟨rate k,h₀,hk,P.estimate k i⟩⟩,h⟩
  let _ := P.C.add
  exact P.cont.sub ((P.C.cont k).comp P.cont)

end Oka.Grauert.Series
