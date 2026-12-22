module

public import Oka.HyperCochainDiagram
public import Oka.HyperStrictSquare

/-! The derived adjoint of a strict diagram intertwines the boundaries of both short exact sequences, without exactness of J. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.mappingCone
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 109000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
variable {S : ShortComplex (CochainComplex.Plus D)}
variable {T : ShortComplex (CochainComplex.Plus C)}
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {J} (d : Diagram J S T)
variable (s : (forgetSeq S).ShortExact) (t : (forgetSeq T).ShortExact)

@[reassoc]
theorem map_pre {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] [HasShift B ℤ]
    (F : A ⥤ B) [F.CommShift ℤ] {X Y Z : A} {r : ℤ} (a : X ⟶ Y) (b : Y ⟶ Z⟦r⟧) :
    ShiftedHom.map (a ≫ b) F = F.map a ≫ ShiftedHom.map b F := by
  unfold ShiftedHom.map
  rw [F.map_comp,assoc]

@[reassoc]
theorem Diagram.boundary :
    delta S s ≫ (lift J d.left)⟦(1 : ℤ)⟧' =
      lift J d.right ≫ ShiftedHom.map (delta T t) J.rightDerivedFunctorPlus := by
  let _ := projection_iso S s
  rw [← cancel_epi (Plus.Q.map (projection S)),projection_delta_assoc,
    lift_shift J _ _ d.connect,lift_natural_assoc J _ _ d.project,
    ← map_pre,projection_delta]
end Oka.Grauert.Hyper.Exchange
