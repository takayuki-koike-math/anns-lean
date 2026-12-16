module

public import ANNS.ChapterII.DerivedChangeResolution

/-! # ANNS II.3.49 and A.1.5. Unsigned translations of complexes and their maps on positive degree homology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionSign

universe u v w z

open HomologicalComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {I J K L : CochainComplex C ℕ} {i : ℕ}


/-- Sign of the comparison in Remark A.1.5. -/
def sign (m : ℕ) : ℤ := (-1 : ℤ) ^ (m*(m+1)/2)

theorem sign_succ (n : ℕ) : sign (n+1) = (-1 : ℤ) ^ (n+1) * sign n := by
  have h : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.two_mul]
    omega
  unfold sign
  rw [h,show (n*(n+1)+2*(n+1))/2 = (n+1)+n*(n+1)/2 by omega,pow_add]

theorem sign_sq (n : ℕ) : sign n * sign n = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

/-- A degree i morphism with commuting unsigned differentials. Retaining the
target index makes it possible to compose shifts without changing complexes. -/
structure Lift (I K : CochainComplex C ℕ) (i : ℕ) where
  f : ∀ (n j : ℕ), (_ : i+n=j) → (I.X n ⟶ K.X j)
  comm : ∀ (n j : ℕ) (e : i+n=j),
    f n j e ≫ K.d j (j+1) = I.d n (n+1) ≫ f (n+1) (j+1) (by omega)

namespace Lift
variable (b : Lift I K i)

def fromMapComponent (φ : I ⟶ K) (n j : ℕ) (e : 0+n=j) : I.X n ⟶ K.X j :=
  φ.f n ≫ eqToHom (congrArg K.X (by omega))

theorem fromMap_comm (φ : I ⟶ K) (n j : ℕ) (e : 0+n=j) :
    fromMapComponent φ n j e ≫ K.d j (j+1) =
      I.d n (n+1) ≫ fromMapComponent φ (n+1) (j+1) (by omega) := by
  have hn : n=j := by omega
  subst hn
  simp [fromMapComponent]

def fromMap (φ : I ⟶ K) : Lift I K 0 where
  f := fromMapComponent φ
  comm := fromMap_comm φ

@[simp] theorem fromMap_f (φ : I ⟶ K) (n : ℕ) :
    (fromMap φ).f n n (zero_add n) = φ.f n := by simp [fromMap,fromMapComponent]

def pre (φ : J ⟶ I) : Lift J K i where
  f n j e := φ.f n ≫ b.f n j e
  comm n j e := by rw [Category.assoc,b.comm,← Category.assoc,φ.comm,Category.assoc]

def map (F : C ⥤ D) [F.Additive] :
    Lift (ResolutionCycles.applied F I) (ResolutionCycles.applied F K) i where
  f n j e := F.map (b.f n j e)
  comm n j e := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp,← F.map_comp,b.comm]

variable (n j : ℕ) (e : i+n=j)

def cycles : I.cycles n ⟶ K.cycles j :=
  K.liftCycles (I.iCycles n ≫ b.f n j e) (j+1) (by simp)
    (by rw [Category.assoc,b.comm,← Category.assoc,iCycles_d,zero_comp])

@[reassoc]
theorem cycles_i : b.cycles n j e ≫ K.iCycles j = I.iCycles n ≫ b.f n j e :=
  K.liftCycles_i _ _ _ _

theorem boundaries :
    I.toCycles n (n+1) ≫ b.cycles (n+1) (j+1) (by omega) =
      b.f n j e ≫ K.toCycles j (j+1) := by
  rw [← cancel_mono (K.iCycles (j+1)),Category.assoc,cycles_i,← Category.assoc,
    toCycles_i,Category.assoc,toCycles_i,b.comm]

def descend : {f : I.homology (n+1) ⟶ K.homology (j+1) //
    I.homologyπ (n+1) ≫ f = b.cycles (n+1) (j+1) (by omega) ≫ K.homologyπ (j+1)} :=
  CokernelCofork.IsColimit.desc' (I.homologyIsCokernel n (n+1) (by simp))
    _ (by rw [← Category.assoc,b.boundaries n j e,Category.assoc,toCycles_comp_homologyπ,comp_zero])

def onH : I.homology (n+1) ⟶ K.homology (j+1) := (b.descend n j e).val

@[reassoc]
theorem π_onH : I.homologyπ (n+1) ≫ b.onH n j e =
    b.cycles (n+1) (j+1) (by omega) ≫ K.homologyπ (j+1) :=
  (b.descend n j e).property

theorem onH_pre (φ : J ⟶ I) (F : C ⥤ D) [F.Additive] :
    ((b.pre φ).map F).onH n j e =
      homologyMap ((F.mapHomologicalComplex _).map φ) (n+1) ≫ (b.map F).onH n j e := by
  rw [← cancel_epi ((ResolutionCycles.applied F J).homologyπ (n+1)), π_onH,
    homologyπ_naturality_assoc, π_onH, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((ResolutionCycles.applied F K).iCycles (j+1)), Category.assoc,
    cycles_i, cycles_i, cyclesMap_i_assoc]
  simp only [pre, map, Functor.map_comp]
  rfl

theorem onH_fromMap (φ : I ⟶ K) (F : C ⥤ D) [F.Additive] :
    ((fromMap φ).map F).onH n n (zero_add n) =
      homologyMap ((F.mapHomologicalComplex _).map φ) (n+1) := by
  rw [← cancel_epi ((ResolutionCycles.applied F I).homologyπ (n+1)), π_onH,
    homologyπ_naturality]
  congr 1
  rw [← cancel_mono ((ResolutionCycles.applied F K).iCycles (n+1)), cycles_i, cyclesMap_i]
  simp only [map, fromMap_f]
  rfl

end Lift

end ANNS.ChapterII.ResolutionSign
