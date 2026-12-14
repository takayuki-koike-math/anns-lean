module

public import ANNS.ChapterI.MonoAssociated

/-! # ANNS p.101 — the literal suspension quotient and its topology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat.PathAtlas

open AlgebraicTopology Path.Homotopic.Quotient
variable {X ι : Type*} [TopologicalSpace X] {b : X} (T : PathAtlas b ι)
  [LocallyPathConnectedSpace X]
variable {G F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (ρ : Rep b G)

theorem associate_translate (g : Pi1 X b) (z : T.Cover) (v : F) :
    T.associate ρ (T.deck g z,v) =
      T.associate ρ (z,ρ (MulOpposite.op g) • v) := by
  change (⟨z.1,ρ (T.read z * MulOpposite.op g) • v⟩ : (T.suspension ρ).TotalSpace (F := F)) =
    ⟨z.1,ρ (T.read z) • (ρ (MulOpposite.op g) • v)⟩
  rw [map_mul,mul_smul]

theorem deck_orbit (z w : T.Cover) (h : T.project z = T.project w) :
    ∃ g : Pi1 X b, T.deck g w = z := by
  rcases z with ⟨x,a⟩
  rcases w with ⟨y,b'⟩
  change x = y at h
  subst y
  let s := T.read ⟨x,b'⟩
  let t := T.read ⟨x,a⟩
  refine ⟨(s⁻¹ * t).unop,?_⟩
  change (⟨x,identityRep b (s * (s⁻¹ * t))⟩ : T.Cover) = _
  rw [mul_inv_cancel_left]
  rfl

theorem associate_injective (z : T.Cover) : Injective (fun v : F ↦ T.associate ρ (z,v)) := by
  intro v w h
  have he := congrArg (fun a : (T.suspension ρ).TotalSpace (F := F) ↦ (show F from a.2)) h
  exact (MulAction.injective (ρ (T.read z))) he

theorem associate_eq_iff (z w : T.Cover × F) : T.associate ρ z = T.associate ρ w ↔
    ∃ g : Pi1 X b, z.1 = T.deck g w.1 ∧ w.2 = ρ (MulOpposite.op g) • z.2 := by
  rcases z with ⟨z,v⟩
  rcases w with ⟨w,u⟩
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := T.deck_orbit z w (congrArg ((T.suspension ρ).projection (F := F)) h)
    rw [T.associate_translate] at h
    exact ⟨g,rfl,T.associate_injective ρ w h.symm⟩
  · rintro ⟨g,hg,hu⟩
    change z = _ at hg
    change u = _ at hu
    rw [hg,hu]
    exact T.associate_translate ρ g w v

def totalMap : C(T.Cover × F,(T.suspension ρ).TotalSpace (F := F)) :=
  ⟨_,T.associate_continuous ρ⟩

def relation : Setoid (T.Cover × F) := Setoid.ker (T.totalMap ρ)

def quotientHomeomorph :
    Quotient (T.relation ρ (F := F)) ≃ₜ (T.suspension ρ).TotalSpace (F := F) :=
  IsQuotientMap.homeomorph (f := T.totalMap ρ) (T.associate_quotient ρ)

theorem quotient_eq_iff (z w : T.Cover × F) :
    Quotient.mk (T.relation ρ) z = Quotient.mk (T.relation ρ) w ↔
      ∃ g : Pi1 X b, z.1 = T.deck g w.1 ∧ w.2 = ρ (MulOpposite.op g) • z.2 :=
  (show _ ↔ T.associate ρ z = T.associate ρ w from Quotient.eq).trans
    (T.associate_eq_iff ρ z w)

theorem quotient_over (z : T.Cover × F) :
    (T.suspension ρ).projection (T.quotientHomeomorph ρ (Quotient.mk (T.relation ρ) z)) =
      T.project z.1 := rfl

end ANNS.CousinData.Flat.PathAtlas
