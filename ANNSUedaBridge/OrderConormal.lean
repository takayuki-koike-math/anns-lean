module

public import ANNSUedaBridge.OrderClass
public import ANNSUeda.ConormalFrame

/-! # ANNS IV.8.3. The conormal power as an abelian sheaf in local frames. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace System
variable {J : Type} {Ω : Set X} {m n : ℕ} (A : System C J Ω)
namespace Power

/-- Coefficients in all the local conormal frames meeting p. -/
abbrev Fiber (A : System C J Ω) (p : C) := {i // p ∈ A.W i} → R p 0

def change (A : System C J Ω) (n : ℕ) (i j : J) (p : C) : R p 0 :=
  Ideal.Quotient.mk _ (scalar p.val (A.transition i j p.val)) ^ (n+1)

def Matches (n : ℕ) (p : C) (f : Fiber A p) :=
  ∀ i j (hi : p ∈ A.W i) (hj : p ∈ A.W j), f ⟨j,hj⟩ = change A n i j p * f ⟨i,hi⟩

def Regular {V : Opens C} (f : (p : V) → Fiber A p.val) :=
  ∀ i, (localPredicate (E := ℂ × ℂ) C 0).pred (U := V ⊓ A.W i)
    (fun p => f ⟨p.val,p.property.1⟩ ⟨i,p.property.2⟩)

/-- The (n+1)-st conormal tensor power in the frame presentation:
on overlaps c_j = t_ij^(n+1) c_i, with every c_i in the reduced structure sheaf. -/
def conormalPower (n : ℕ) : Coeff (Fiber A) where
  pred f := (∀ p,Matches A n p.val (f p)) ∧ Regular A f
  res := by
    intro V W r f h
    refine ⟨fun p => h.1 ⟨p.val,r.le p.property⟩,fun i => ?_⟩
    exact (localPredicate (E := ℂ × ℂ) C 0).res
      (homOfLE (inf_le_inf_right (A.W i) r.le)) _ (h.2 i)
  locality := by
    intro V f h
    constructor
    · intro p
      obtain ⟨D,hp,r,hr⟩ := h p
      exact hr.1 ⟨p.val,hp⟩
    intro i
    apply TopCat.LocalPredicate.locality
    intro p
    obtain ⟨D,hp,r,hr⟩ := h ⟨p.val,p.property.1⟩
    exact ⟨D ⊓ A.W i,⟨hp,p.property.2⟩,homOfLE (inf_le_inf_right _ r.le),hr.2 i⟩
  zero_mem := by
    intro V
    exact ⟨fun p i j _ _ => (mul_zero _).symm,fun i => (0 : S (V ⊓ A.W i) 0).property⟩
  add_mem := by
    intro V f g hf hg
    refine ⟨fun p i j hi hj => ?_,fun i => local_add C 0 (hf.2 i) (hg.2 i)⟩
    exact (congrArg₂ (· + ·) (hf.1 p i j hi hj) (hg.1 p i j hi hj)).trans
      (mul_add _ _ _).symm
  neg_mem := by
    intro V f hf
    refine ⟨fun p i j hi hj => ?_,fun i => local_neg C 0 (hf.2 i)⟩
    exact (congrArg Neg.neg (hf.1 p i j hi hj)).trans (mul_neg _ _).symm

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
