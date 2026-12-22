module

public import ANNSUeda.GaugeSystem

/-! # ANNS IV.8.13. A single finite cover and the prescribed linear part. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

def System.Linear (A : System C J Ω) : Prop :=
  ∀ j k x, x ∈ A.domain j ∩ A.domain k →
    A.coord j x = A.transition j k x * A.coord k x

def ofFlat (B : Main.FlatDefiningSystem (ℂ × ℂ) X K C Ψ) : System C K Ψ where
  toCover := B.toScalarDefiningCover
  transition := B.transition
  locally_constant := B.locally_constant
  unit_norm := B.unit_norm
  cocycle := B.cocycle

theorem ofFlat_linear (B : Main.FlatDefiningSystem (ℂ × ℂ) X K C Ψ) :
    (ofFlat B).Linear := B.equation

def System.toFlat (A : System C J Ω) (h : A.Linear) :
    Main.FlatDefiningSystem (ℂ × ℂ) X J C Ω where
  toScalarDefiningCover := A.toCover
  transition := A.transition
  locally_constant := A.locally_constant
  unit_norm := A.unit_norm
  equation := h
  diagonal := A.diagonal
  cocycle := A.cocycle

theorem Change.linear (F : Change A B L) (hb : B.Linear) : F.system.Linear := by
  intro i j x hx
  change F.c i * B.coord (F.right i) x =
    A.transition (F.left i) (F.left j) x * (F.c j * B.coord (F.right j) x)
  rw [hb _ _ x ⟨F.in_right i hx.1,F.in_right j hx.2⟩,← mul_assoc,F.law i j x hx,mul_assoc]

/-- There is one common neighborhood. Exact linear equations hold on the
whole of each open overlap and the prescribed first jet is unchanged. -/
def System.Linearizes (A : System C J Ω) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Ψ : Set X) (B : System C K Ψ) (ι : K → J),
    Ψ = ⋃ i,B.domain i ∧ A.Matches B ι ∧ B.Linear

variable [T2Space X]

theorem System.Linear.order (h : A.Linear) (m : ℕ) : A.Order m := by
  intro i j x hx
  suffices hh : scalar x (A.transition i j x) * germ A.toCover j x hx.2.2 =
      germ A.toCover i x hx.2.1 by rw [hh,sub_self];exact Ideal.zero_mem _
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X),A.transition i j x * A.coord j y = A.coord i y
  rw [nhdsSet_singleton]
  filter_upwards [A.eventually_transition i j x hx.2,
    ((A.isOpen i).inter (A.isOpen j)).mem_nhds hx.2] with y e hy
  exact (congrArg (· * A.coord j y) e.symm).trans (h i j y hy).symm

theorem System.linearizes_iff (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1) :
    A.Linearizes ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  constructor
  · rintro ⟨K,hK,Ψ,B,_,_,_,h⟩
    exact ⟨K,hK,Ψ,⟨B.toFlat h⟩⟩
  rintro ⟨K,_,Ψ,⟨B⟩⟩
  classical
  obtain ⟨t,⟨F⟩⟩ := Gauge.exists_change hs hc ha ((ofFlat_linear B).order 1)
  exact ⟨t,inferInstance,_,F.system,F.left,rfl,F.aligned,F.linear (ofFlat_linear B)⟩

theorem System.Linearizes.infinite (h : A.Linearizes) : A.Infinite := by
  obtain ⟨K,_,Ψ,B,ι,_,hal,hl⟩ := h
  exact fun n => ⟨K,Ψ,B,ι,hal,hl.order _⟩

end
end ANNS.ChapterIV.SmoothCurve
