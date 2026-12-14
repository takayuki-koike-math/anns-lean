module

public import ANNS.ChapterI.LineCochains

/-! # Closed triples and equality in the integral Čech quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
open CechCochains Integral.NonnegativeCohomology
variable {P : Good X ι}

abbrev Cycles (P : Good X ι) := cycles (coboundary P.U ℤ) 2
abbrev H2 (P : Good X ι) := Integral.CechComplexCoefficients.Cohomology P.U ℤ 2

def toH (n : Cycles P) : H2 P :=
  classOf (coboundary P.U ℤ) (coboundary_coboundary P.U ℤ) 2 n

theorem toH_surjective (P : Good X ι) : Surjective (toH (P := P)) :=
  Submodule.mkQ_surjective _

theorem closed (n : Cycles P) {i j k l : ι} {x : X}
    (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hk : x ∈ P.U k) (hl : x ∈ P.U l) :
    tripleAt n.val j k l - tripleAt n.val i k l + tripleAt n.val i j l -
      tripleAt n.val i j k = 0 := by
  let t : Tuple P.U 3 := ⟨![i,j,k,l],x,by
    intro a;fin_cases a;exact hi;exact hj;exact hk;exact hl⟩
  have h : coboundary P.U ℤ 2 n.val t = 0 := congrFun (LinearMap.mem_ker.mp n.property) t
  rw [delta_two] at h
  exact h

def ofClosed (n : ι → ι → ι → ℤ) (h : ∀ i j k l x,x ∈ P.U i → x ∈ P.U j →
    x ∈ P.U k → x ∈ P.U l → n j k l - n i k l + n i j l - n i j k = 0) :
    Cycles P := by
  refine ⟨mkTriple P n,LinearMap.mem_ker.mpr ?_⟩
  funext t
  obtain ⟨x,hx⟩ := t.2
  change coboundary P.U ℤ 2 _ t = 0
  rw [delta_two,tripleAt_mk n (hx 1) (hx 2) (hx 3),tripleAt_mk n (hx 0) (hx 2) (hx 3),
    tripleAt_mk n (hx 0) (hx 1) (hx 3),tripleAt_mk n (hx 0) (hx 1) (hx 2)]
  exact h _ _ _ _ x (hx 0) (hx 1) (hx 2) (hx 3)

theorem class_eq (n n' : Cycles P) : toH n = toH n' ↔
    ∃ m : ι → ι → ℤ,∀ i j k x,x ∈ P.U i → x ∈ P.U j → x ∈ P.U k →
      tripleAt n.val i j k - tripleAt n'.val i j k = m j k - m i k + m i j := by
  change (Submodule.Quotient.mk n : H2 P) = Submodule.Quotient.mk n' ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨pairAt m,fun i j k x hi hj hk ↦ ?_⟩
    let t : Tuple P.U 2 := ⟨![i,j,k],x,by intro a;fin_cases a;exact hi;exact hj;exact hk⟩
    have e : n.val t - n'.val t = coboundary P.U ℤ 1 m t :=
      congrArg (fun c : Cycles P ↦ c.val t) hm.symm
    rw [← tripleAt_tuple n.val t,← tripleAt_tuple n'.val t,delta_one] at e
    exact e
  · rintro ⟨m,h⟩
    refine ⟨mkPair P m,Subtype.ext ?_⟩
    funext t
    obtain ⟨x,hx⟩ := t.2
    change coboundary P.U ℤ 1 _ t = n.val t - n'.val t
    rw [delta_one,pairAt_mk m (hx 1) (hx 2),pairAt_mk m (hx 0) (hx 2),
      pairAt_mk m (hx 0) (hx 1),← tripleAt_tuple n.val t,← tripleAt_tuple n'.val t]
    exact (h _ _ _ x (hx 0) (hx 1) (hx 2)).symm

end ANNS.LineClass
