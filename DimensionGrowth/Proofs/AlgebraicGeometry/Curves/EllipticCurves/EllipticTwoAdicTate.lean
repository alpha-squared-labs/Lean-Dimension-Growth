/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticArtinSchreierTorsion
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.ZMod

/-! The AS twist of the scalar-extended inverse limit of the actual
two-power torsion groups. Scalars act on level n by reduction modulo
2^n, as in TauCeti.Algebra.Module.Torsion.TateModule. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve TensorProduct
namespace DimensionGrowth.EllipticArtinSchreier

variable (A : Type*) [AddCommGroup A]

abbrev TwoLevel (n : ℕ) := AddSubgroup.torsionBy A ((2^n:ℕ):ℤ)

scoped instance levelMod (n : ℕ) : Module (ZMod (2^n)) (TwoLevel A n) :=
  AddSubgroup.torsionBy.zmodModule

scoped instance levelPadic (n : ℕ) : Module ℤ_[2] (TwoLevel A n) :=
  Module.compHom _ (PadicInt.toZModPow n)

open scoped EllipticArtinSchreier

def doubleAdd (n : ℕ) : TwoLevel A (n+1) →+ TwoLevel A n where
  toFun z := ⟨(2:ℕ) • (z:A),by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [←mul_nsmul,←pow_succ']
    exact AddSubgroup.torsionBy.nsmul_iff.mp z.property⟩
  map_zero' := Subtype.ext (nsmul_zero ..)
  map_add' _ _ := Subtype.ext (nsmul_add ..)

def doubleLinear (n : ℕ) : TwoLevel A (n+1) →ₗ[ℤ_[2]] TwoLevel A n where
  __ := doubleAdd A n
  map_smul' a x := by
    change doubleAdd A n (PadicInt.toZModPow (n+1) a • x)=PadicInt.toZModPow n a • doubleAdd A n x
    rw [←PadicInt.cast_toZModPow n (n+1) n.le_succ a]
    let c := PadicInt.toZModPow (n+1) a
    change doubleAdd A n (c • x)=(ZMod.cast c:ZMod (2^n)) • doubleAdd A n x
    rw [←c.intCast_zmod_cast,Int.cast_smul_eq_zsmul,map_zsmul,
      ZMod.cast_intCast (R:=ZMod (2^n)) (pow_dvd_pow 2 n.le_succ),Int.cast_smul_eq_zsmul]

/-- The integral Tate module, defined by its compatible torsion points. -/
def twoAdicTate : Submodule ℤ_[2] (∀ n,TwoLevel A n) where
  carrier := {z | ∀ n,doubleLinear A n (z (n+1))=z n}
  zero_mem' n := map_zero _
  add_mem' {x y} hx hy n := by change doubleLinear A n (_+_)=_;rw [map_add,hx n,hy n];rfl
  smul_mem' a x hx n := by change doubleLinear A n (a • _)=_;rw [map_smul,hx n];rfl

variable {A}
def pointLevelMap (h : A →+ A) (n : ℕ) : TwoLevel A n →+ TwoLevel A n :=
  (h.comp (AddSubgroup.torsionBy A ((2^n:ℕ):ℤ)).subtype).codRestrict _ fun z ↦ by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    change (2^n:ℕ) • h (z:A)=0
    rw [←map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp z.property,map_zero]

/-- Galois acts on the integral Tate module coordinatewise. This
construction is used over both the geometric generic point and
the residue fields of smooth fibres. -/
def pointTateAction {F E : Type*} [Field F] [Field E] [DecidableEq E] [Algebra F E]
    (W : WeierstrassCurve F) :
    Representation ℤ_[2] (Gal(E/F)) (twoAdicTate (W⁄E).toAffine.Point) where
  toFun g :=
    let F := WeierstrassCurve.Affine.Point.map (W':=W) g.toAlgHom
    { toFun := fun x ↦ ⟨fun n ↦ pointLevelMap F n (x.val n), fun n ↦ by
        apply Subtype.ext
        have eq := congrArg Subtype.val (x.property n)
        change (2:ℕ) • F _=F _
        rw [←map_nsmul]
        exact congrArg F eq⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ (pointLevelMap F n).map_add (x.val n) (y.val n))
      map_smul' := fun a x ↦ Subtype.ext (funext fun n ↦ ZMod.map_smul (pointLevelMap F n) (PadicInt.toZModPow n a) (x.val n)) }
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ Subtype.ext (WeierstrassCurve.Affine.Point.map_id _))
  map_mul' g h := LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ Subtype.ext
    (WeierstrassCurve.Affine.Point.map_map (W':=W) h.toAlgHom g.toAlgHom _).symm)

variable {k : Type} [Field k] (W : WeierstrassCurve (RatFunc k))

abbrev curveTate := twoAdicTate (W⁄(GenericPoint k)).toAffine.Point

abbrev curveTateAction : Representation ℤ_[2] (GeometricGroup k) (curveTate W) :=
  pointTateAction W

theorem curveTateAction_one_of_torsion (g : GeometricGroup k)
    (fix : ∀ (n : ℕ) (P : (W⁄(GenericPoint k)).toAffine.Point),(2^n:ℕ) • P=0 → pointMotion W g P=P) :
    curveTateAction W g=1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact fix n (x.val n).val (AddSubgroup.torsionBy.nsmul_iff.mp (x.val n).property)

theorem actualTateTwist_of_translation {p : ℕ} [Fact p.Prime] [CharP k p] (large : 3<p)
    (y : GenericPoint k) (f : GeometricGroup k →* Multiplicative (ZMod p))
    (onto : Function.Surjective f) (move : ∀ g : GeometricGroup k,g y=y+(ZMod.cast (f g).toAdd : GenericPoint k))
    (χ : Multiplicative (ZMod p) →* Coeffˣ) (nt : χ≠1) :
    Subsingleton (twistIntegral (curveTateAction W) (χ.comp f)).Coinvariants := by
  obtain ⟨b,hb⟩ : ∃ b,χ b≠1 := by by_contra! h;exact nt (MonoidHom.ext h)
  obtain ⟨g,over,fix⟩ := ellipticTwoPower_AS_independence large W y f onto move b
  have trivial := curveTateAction_one_of_torsion W g fix
  apply coefficientTwist_coinvariants _ _ g
  · change (curveTateAction W g).baseChange Coeff = 1
    rw [trivial,LinearMap.baseChange_one]
  · simpa only [MonoidHom.comp_apply,over] using hb

/-- The AS character attached to c·t has vanishing coinvariants on the
actual geometric Tate module after extending scalars. This uses every
level of the compatible torsion tower and requires no rank assumption. -/
theorem actualTateTwist_coinvariants {p : ℕ} [Fact p.Prime] [CharP k p] (large : 3<p)
    (c : k) (nc : c≠0) (χ : Multiplicative (ZMod p) →* Coeffˣ) (nt : χ≠1) :
    ∃ (y : GenericPoint k) (f : GeometricGroup k →* Multiplicative (ZMod p)),
      y^p-y=algebraMap (RatFunc k) (GenericPoint k) (RatFunc.C c*RatFunc.X) ∧ Function.Surjective f ∧
      (∀ g : GeometricGroup k,g y=y+(ZMod.cast (f g).toAdd : GenericPoint k)) ∧
      Subsingleton (twistIntegral (curveTateAction W) (χ.comp f)).Coinvariants := by
  obtain ⟨y,f,root,onto,move⟩ := linearAS_translation c nc (p:=p)
  exact ⟨y,f,root,onto,move,actualTateTwist_of_translation W large y f onto move χ nt⟩

end DimensionGrowth.EllipticArtinSchreier
