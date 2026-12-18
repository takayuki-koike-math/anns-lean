module

public import Oka.FrameStep

/-! One pair of finite matrices computes every stalk in a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {C : Tower S} {P : Columns (C.X (n+1)) U J} {i : V ≤ U} {Q : Columns (C.X n) V P.I}

theorem block_initial (C : Tower S) (n : ℕ) (h : p ∈ O) :
    let _ := StalkRing.ring D p
    block (C := C) (n := n) D c (initial _ O) h = Block.blank (cochains D c C p) n := by
  let _ := StalkRing.ring D p
  unfold block Block.blank
  congr 1

theorem LocalTail.ready {P : Columns (C.X n) U J} (t : LocalTail C O n P) (h : p ∈ U) :
    let _ := StalkRing.ring D p
    Ready ⊥ (cochains D c C p) n (block (C := C) D c P h) := by
  let _ := StalkRing.ring D p
  induction t with
  | top n hb =>
    rw [block_initial]
    exact .top n (hb.at_stalk D c p)
  | @cons n U V J P i Q s t ih =>
    obtain ⟨fJ⟩ := t.finite
    exact .cons (s.step D c h) (ih (i h))

def LocalMatrices (C : Tower S) (O : Opens Y) (n : ℕ) (p : Y) : Prop :=
  ∃ (V : Opens Y), V ≤ O ∧ p ∈ V ∧
    ∃ (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K)
      (v : I → Row S J V) (w : J → Row S K V),
      ∀ x : V, let _ := StalkRing.ring D x.val
        Presents (cochains D c C x.val) n ⊥ (matrix D v x.property) (matrix D w x.property)

theorem PairAt.matrices (h : PairAt C O n p) : LocalMatrices D c C O n p := by
  obtain ⟨U,V,i,J,P,Q,hv,s,t⟩ := h
  obtain ⟨fJ⟩ := t.finite
  refine ⟨V,i.trans t.le,hv,Q.I,P.I,J,Q.finite,P.finite,fJ,Q.m,fun l => cut i (P.m l),?_⟩
  rintro ⟨x,hx⟩
  let _ := StalkRing.ring D x
  exact ⟨block (C := C) D c Q hx,block (C := C) D c P (i hx),
    rfl,(matrix_cut D P.m i hx).symm,s.step D c hx,t.ready D c (i hx)⟩

theorem HasModels.matrices {m : ℕ} (hc : HasModels C O)
    (hr : Coherent S (SheafOfModules.unit S)) (hb : Bounded C m)
    (hp : p ∈ O) (n : ℕ) : LocalMatrices D c C O n p :=
  (hc.pair hr hb hp n).matrices D c
end Oka.Grauert.Perfect
