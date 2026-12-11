/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.WildInertiaRank
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.RatFunc.Valuation
public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Galois.Infinite

/-! A prime-order twist of the actual rank-two elliptic Tate module
has zero geometric coinvariants in characteristic greater than three.
The characteristic polynomial of a rational 2-adic matrix excludes a
primitive p-th root already for one geometric group element. -/

@[expose] public noncomputable section
open Polynomial Module
open scoped Classical TensorProduct IntermediateField WithZero
namespace DimensionGrowth
namespace EllipticArtinSchreier

abbrev Coeff := AlgebraicClosure ℚ_[2]

/-- Scalar extension of an integral representation to the algebraic closure of the 2-adics. -/
def extendIntegral {G V : Type*} [Group G] [AddCommGroup V] [Module ℤ_[2] V]
    (ρ : Representation ℤ_[2] G V) : Representation Coeff G (Coeff ⊗[ℤ_[2]] V) where
  toFun g := (ρ g).baseChange Coeff
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

/-- Tensoring by a character, with the coefficient line absorbed into the carrier. -/
def coefficientTwist {G V : Type*} [Group G] [AddCommGroup V] [Module Coeff V]
    (ρ : Representation Coeff G V) (χ : G →* Coeffˣ) : Representation Coeff G V where
  toFun g := (χ g : Coeff) • ρ g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    simp only [map_mul,Units.val_mul,mul_apply_eq_comp,LinearMap.smul_apply,
      map_smul,smul_smul,mul_comm]

abbrev twistIntegral {G V : Type*} [Group G] [AddCommGroup V] [Module ℤ_[2] V]
    (ρ : Representation ℤ_[2] G V) (χ : G →* Coeffˣ) :=
  coefficientTwist (extendIntegral ρ) χ

/-- A single nontrivial scalar on the twisted module annihilates the
space of coinvariants, in any dimension. -/
theorem coefficientTwist_coinvariants {G V : Type*} [Group G] [AddCommGroup V] [Module Coeff V]
    (ρ : Representation Coeff G V) (χ : G →* Coeffˣ) (g : G) (fixed : ρ g = 1) (non : χ g ≠ 1) :
    Subsingleton (coefficientTwist ρ χ).Coinvariants := by
  let τ := coefficientTwist ρ χ
  let L := Representation.Coinvariants.mk τ
  have zero (v : V) : L v = 0 := by
    have eq := Representation.Coinvariants.mk_self_apply τ g v
    change L ((χ g:Coeff) • (ρ g) v) = L v at eq
    rw [fixed,one_apply_eq_self,map_smul] at eq
    have kill : ((χ g:Coeff)-1) • L v=0 := by rw [sub_smul,eq,one_smul,sub_self]
    exact (smul_eq_zero.mp kill).resolve_left (sub_ne_zero.mpr (fun h ↦ non (Units.ext h)))
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := Representation.Coinvariants.mk_surjective τ x
  obtain ⟨w,rfl⟩ := Representation.Coinvariants.mk_surjective τ y
  exact (zero v).trans (zero w).symm

theorem integralTwist_coinvariants {G V : Type*} [Group G] [AddCommGroup V] [Module ℤ_[2] V]
    [Module.Finite ℤ_[2] V] [Module.Free ℤ_[2] V] (ρ : Representation ℤ_[2] G V) {p : ℕ}
    [hp : Fact p.Prime] (large : 2^(finrank ℤ_[2] V)<p) (odd : ¬2∣p)
    (χ : G →* Coeffˣ) (g : G) (primitive : IsPrimitiveRoot (χ g : Coeff) p) :
    Subsingleton (twistIntegral ρ χ).Coinvariants := by
  let E := TensorProduct ℤ_[2] Coeff V
  let T := (ρ g).baseChange Coeff
  let P := (ρ g).charpoly.map (algebraMap ℤ_[2] ℚ_[2])
  let z : Coeff := (χ g : Coeff)⁻¹
  have degree : P.natDegree=finrank ℤ_[2] V :=
    ((ρ g).charpoly_monic.natDegree_map _).trans (ρ g).charpoly_natDegree
  have rational : T.charpoly=P.map (algebraMap ℚ_[2] Coeff) := by
    dsimp only [P]
    rw [Polynomial.map_map,←IsScalarTower.algebraMap_eq ℤ_[2] ℚ_[2] Coeff]
    exact LinearMap.charpoly_baseChange _ _
  have nonzero : T.charpoly.eval z≠0 := by
    rw [rational,←Polynomial.eval₂_eq_eval_map,←Polynomial.aeval_def]
    intro zero
    have bound := natDegree_le_of_dvd (minpoly.dvd ℚ_[2] z zero) ((ρ g).charpoly_monic.map _).ne_zero
    rw [degree] at bound
    exact large.not_ge ((padicTwo_primitiveRoot_degree odd primitive.inv).trans
      (Nat.pow_le_pow_right (by decide) bound))
  let A : Module.End Coeff E := algebraMap Coeff _ z-T
  have onto : Function.Surjective A := by
    have unit : IsUnit A := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (T.eval_charpoly z ▸ nonzero))
    obtain ⟨u,eq⟩ := unit
    rw [←eq]
    exact (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ u).surjective
  let τ := twistIntegral ρ χ
  let L := Representation.Coinvariants.mk τ
  have eq (v : E) : L (T v)=z • L v := by
    have h : (χ g : Coeff) • L (T v)=L v := by
      have hz := Representation.Coinvariants.mk_self_apply τ g v
      change L ((χ g : Coeff) • T v)=L v at hz
      simpa only [map_smul] using hz
    rw [←h,smul_smul,show z*(χ g : Coeff)=1 from inv_mul_cancel₀ (χ g).ne_zero,one_smul]
  have zero (w : E) : L w=0 := by
    obtain ⟨v,rfl⟩ := onto w
    change L (z • v-T v)=0
    rw [map_sub,map_smul,eq,sub_self]
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := Representation.Coinvariants.mk_surjective τ x
  obtain ⟨w,rfl⟩ := Representation.Coinvariants.mk_surjective τ y
  exact (zero v).trans (zero w).symm

abbrev GenericPoint (k : Type) [Field k] := SeparableClosure (RatFunc k)
abbrev GeometricGroup (k : Type) [Field k] := GenericPoint k ≃ₐ[RatFunc k] GenericPoint k

/-- The actual absolute Galois action translates a root of
y^p−y=c·t by all elements of the prime field, for every nonzero c. -/
theorem linearAS_translation {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (c : k) (nc : c≠0) :
    ∃ (y : GenericPoint k) (f : GeometricGroup k →* Multiplicative (ZMod p)),
      y^p-y=algebraMap (RatFunc k) (GenericPoint k) (RatFunc.C c*RatFunc.X) ∧
      Function.Surjective f ∧ ∀ g : GeometricGroup k,g y=y+(ZMod.cast (f g).toAdd : GenericPoint k) := by
  let F := RatFunc k
  let L := GenericPoint k
  let u : F := RatFunc.C c*RatFunc.X
  let v := RatFunc.inftyValuation k
  let : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have pole : v.ord u= -1 := by simp [v,u,Valuation.ord_def,nc]
  have classNonzero (w : F) : w^p-w≠u := by
    apply Ne.symm (v.ne_pow_sub_self_of_ord_neg_of_not_dvd hp.out.one_lt (by rw [pole];decide) ?_ w)
    rw [pole,dvd_neg]
    exact fun h ↦ hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h))
  obtain ⟨y,hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C (n:=p) (1:L) (-1) (-(algebraMap F L u))
    (CharP.cast_eq_zero _ _) hp.out.two_le (neg_ne_zero.mpr one_ne_zero)
  have root : y^p-y=algebraMap F L u := by linear_combination hy
  let E := F⟮y⟯
  let Y : E := IntermediateField.AdjoinSimple.gen F y
  have rE : Y^p-Y=algebraMap F E u := Subtype.ext root
  have generates : F⟮Y⟯=⊤ := IntermediateField.lift_injective _ (by simp [Y,E])
  let := TauCeti.ArtinSchreier.isGalois rE generates
  let restriction := AlgEquiv.restrictNormalHom (F:=F) (K₁:=L) E
  let deck := TauCeti.ArtinSchreier.autEquivZmod rE generates classNonzero
  let f := deck.toMonoidHom.comp restriction
  refine ⟨y,f,root,deck.surjective.comp (AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=E) L),?_⟩
  intro g
  have move := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom rE (restriction g)
  calc
    g y = ((restriction g Y : E):L) := (AlgEquiv.restrictNormal_commutes g E Y).symm
    _ = _ := by
      rw [move]
      change _=y+(ZMod.cast (deck (restriction g)).toAdd:L)
      rw [TauCeti.ArtinSchreier.autEquivZmod_apply]
      simp only [ZMod.cast_eq_val]
      rfl

/-- Every nontrivial coefficient character of the geometric deck
translations supplies a primitive p-th root in the twisting representation. -/
theorem twist_coinvariants_of_translation {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℤ_[2] V] [Module.Finite ℤ_[2] V] [Module.Free ℤ_[2] V]
    (ρ : Representation ℤ_[2] (GeometricGroup k) V) (rank : finrank ℤ_[2] V≤2) (large : 3<p)
    (f : GeometricGroup k →* Multiplicative (ZMod p)) (onto : Function.Surjective f)
    (χ : Multiplicative (ZMod p) →* Coeffˣ) (nontrivial : χ≠1) :
    Subsingleton (twistIntegral ρ (χ.comp f)).Coinvariants := by
  obtain ⟨b,hb⟩ : ∃ b,χ b≠1 := by by_contra! h;exact nontrivial (MonoidHom.ext h)
  obtain ⟨g,hg⟩ := onto b
  have powp : b^p=1 := by simpa [ZMod.card] using (pow_card_eq_one' (x:=b))
  have non : (χ b:Coeff)≠1 := fun h ↦ hb (Units.ext h)
  have unitPow : (χ b)^p=1 := by rw [←map_pow,powp,map_one]
  have primitive : IsPrimitiveRoot (χ b:Coeff) p := IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime (congrArg Units.val unitPow) non)
  have odd : ¬2∣p := fun h ↦ by rcases (Nat.dvd_prime hp.out).mp h with a|a <;> omega
  have ne : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp.out
  exact integralTwist_coinvariants ρ ((Nat.pow_le_pow_right (by decide) rank).trans_lt (by omega)) odd
    (χ.comp f) g (by simpa only [MonoidHom.comp_apply,hg] using primitive)

end EllipticArtinSchreier
end DimensionGrowth
