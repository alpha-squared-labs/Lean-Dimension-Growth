/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.PuncturedDivisorClasses
public import Mathlib.Data.ZMod.QuotientGroup

/-! Degree and restriction at a single deleted point, on divisor classes and their reductions. -/
@[expose] public noncomputable section
open TauCeti.AlgebraicGeometry (WeilDivisor)
open DimensionGrowth.DivisorMoving
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
section Classes
variable {X G : Type*} [AddCommGroup G] (p : G →+ WeilDivisor X) (hp : ∀ a, WeilDivisor.degree (p a) = 0)
  (o : X)
local notation "Q" => WeilDivisor {x : X // x ≠ o} ⧸ ((restrictAway o).comp p).range

/-- Degree and restriction away from a point determine a divisor class.
Every pair occurs, since a multiple of the missing point changes only the degree. -/
def weilClassPunctureDegree : (WeilDivisor X ⧸ p.range) ≃+ Q × ℤ := by
  let r := restrictAway o
  let q := QuotientAddGroup.mk' (r.comp p).range
  let Φ := (q.comp r).prod WeilDivisor.degree
  have ro : r (WeilDivisor.ofPoint o) = 0 := WeilDivisor.pullback_ofPoint_of_notMem_range _
    (fun ⟨x,h⟩ ↦ x.property h)
  apply QuotientAddGroup.liftEquiv (φ := Φ)
  · rintro ⟨b,n⟩
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    let z := (degreeZeroPuncture o).symm d
    have rz : r z.val = d := (degreeZeroPuncture o).apply_symm_apply d
    refine ⟨z.val + n • WeilDivisor.ofPoint o,Prod.ext ?_ ?_⟩
    · change q (r (_ + _)) = q d
      rw [map_add,map_zsmul,ro,smul_zero,add_zero,rz]
    · change WeilDivisor.degree (_ + _) = n
      rw [map_add,map_zsmul,z.property,WeilDivisor.degree_ofPoint,zero_add,zsmul_one,Int.cast_id]
  · ext d
    constructor
    · rintro ⟨a,rfl⟩
      exact Prod.ext ((QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩) (hp a)
    · intro hd
      have h₁ : q (r d) = 0 := congrArg Prod.fst (show Φ d = 0 from hd)
      have h₂ : WeilDivisor.degree d = 0 := congrArg Prod.snd (show Φ d = 0 from hd)
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp h₁
      have hzero : d - p a = 0 := by
        have he := eq_point_of_restrictAway_eq_zero o (d - p a) (by
          change r (d - p a) = 0
          rw [map_sub, ← show r (p a) = r d from ha,sub_self])
        have hd := congrArg WeilDivisor.degree he
        rw [map_sub,h₂,hp,sub_self,map_zsmul,WeilDivisor.degree_ofPoint,zsmul_one,Int.cast_id] at hd
        rwa [← hd,zero_smul] at he
      exact ⟨a,(sub_eq_zero.mp hzero).symm⟩

theorem weilClassPunctureDegree_mk (d : WeilDivisor X) :
    weilClassPunctureDegree p hp o (QuotientAddGroup.mk d) =
      (QuotientAddGroup.mk (restrictAway o d),WeilDivisor.degree d) := rfl
end Classes

local notation "modTwo" A:arg => A ⧸ (nsmulAddMonoidHom (α := A) 2).range

def modTwoCongr {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    modTwo M ≃+ modTwo N := by
  apply QuotientAddGroup.congr _ _ e
  rw [← AddMonoidHom.range_comp]
  apply le_antisymm
  · rintro _ ⟨m,rfl⟩
    exact ⟨e m,(map_nsmul e 2 m).symm⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨e.symm n,by change e (2 • e.symm n) = 2 • n; rw [map_nsmul,e.apply_symm_apply]⟩

theorem modTwoCongr_mk {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (m : M) :
    modTwoCongr e (QuotientAddGroup.mk m) = QuotientAddGroup.mk (e m) := rfl

def modTwoProdInt (M : Type*) [AddCommGroup M] : modTwo (M × ℤ) ≃+ (modTwo M) × ZMod 2 := by
  let q := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := M) 2).range
  let c := (Int.castRingHom (ZMod 2)).toAddMonoidHom
  let r := q.prodMap c
  apply QuotientAddGroup.liftEquiv (φ := r)
  · rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective v
    exact ⟨(x,n),rfl⟩
  · ext ⟨x,n⟩
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      apply Prod.ext
      · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,congrArg Prod.fst h⟩
      · change (n : ZMod 2) = 0
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        exact ⟨b,by simpa [nsmul_eq_mul] using (congrArg Prod.snd h).symm⟩
    · intro hz
      have hx : q x = 0 := congrArg Prod.fst hz
      have hn : (n : ZMod 2) = 0 := congrArg Prod.snd hz
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hn
      exact ⟨(a,b),Prod.ext ha (by simpa [nsmul_eq_mul] using hb.symm)⟩
theorem modTwoProdInt_mk {M : Type*} [AddCommGroup M] (x : M × ℤ) :
    modTwoProdInt M (QuotientAddGroup.mk x) = (QuotientAddGroup.mk x.1,(x.2 : ZMod 2)) := rfl


/-- Reduce an integral degree splitting modulo two, and express its first
factor in any coordinates for the same quotient. -/
def modTwoDegreeSplitting {A M B : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup B]
    (e : A ≃+ M × ℤ) (v : B ≃+ modTwo M) : modTwo A ≃+ B × ZMod 2 :=
  (modTwoCongr e).trans ((modTwoProdInt M).trans (v.symm.prodCongr (AddEquiv.refl (ZMod 2))))

theorem modTwoDegreeSplitting_mk_snd {A M B : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup B]
    (e : A ≃+ M × ℤ) (v : B ≃+ modTwo M) (a : A) :
    (modTwoDegreeSplitting e v (QuotientAddGroup.mk a)).2 = ((e a).2 : ZMod 2) := rfl

end DimensionGrowth.EtaleCompactSections
