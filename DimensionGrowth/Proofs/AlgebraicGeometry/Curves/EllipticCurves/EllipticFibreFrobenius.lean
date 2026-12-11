/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwoAdicTate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! Geometric Frobenius on the dual of the two-adic Tate module
of an individual smooth fibre. Every finite matrix below acts on
the actual torsion points of the same elliptic curve. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve TensorProduct
open WeierstrassCurve Module
namespace DimensionGrowth.EllipticArtinSchreier

variable {k E : Type} [Field k] [Fintype k] [Field E] [DecidableEq E] [Algebra k E] [Algebra.IsAlgebraic k E]

abbrev arithmeticFrobenius (k E : Type) [Field k] [Fintype k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E] :=
  FiniteField.frobeniusAlgEquivOfAlgebraic k E

/-- The actual fixed point count entering the determinant of 1−Fr.
This includes the identity point of the elliptic curve. -/
theorem frobenius_fixedCount (W : WeierstrassCurve k) [W.IsElliptic] :
    {P : (W⁄E).toAffine.Point |
      Affine.Point.map (W':=W) (arithmeticFrobenius k E).toAlgHom P = P}.ncard = W.pointCount := by
  rw [pointCount_eq_card_point]
  have fr : (arithmeticFrobenius k E).toAlgHom = FiniteField.frobeniusAlgHom k E :=
    AlgHom.ext fun x ↦ by simp [arithmeticFrobenius]
  rw [fr]
  exact Affine.Point.ncard_setOf_map_frobeniusAlgHom_eq_self W

abbrev torsionLevelAction (W : WeierstrassCurve k) (n : ℕ) (σ : Gal(E/k)) :
    Module.End (ZMod (2^n)) (TwoLevel (W⁄E).toAffine.Point n) :=
  let f := pointLevelMap (Affine.Point.map (W':=W) σ.toAlgHom) n
  { __ := f, map_smul' := ZMod.map_smul f }

/-- At every finite level, a fixed torsion point descends uniquely to
a torsion point of the same order over the finite field. -/
def rationalTorsionEquivFrobeniusKernel [DecidableEq k] (W : WeierstrassCurve k) (n : ℕ) :
    TwoLevel W.toAffine.Point n ≃+
      LinearMap.ker (1 - torsionLevelAction W n (arithmeticFrobenius k E)) := by
  let B : W.toAffine.Point →+ (W⁄E).toAffine.Point := Affine.Point.baseChange (W':=W) k E
  let F := Affine.Point.map (W':=W) (arithmeticFrobenius k E).toAlgHom
  have fr : (arithmeticFrobenius k E).toAlgHom = FiniteField.frobeniusAlgHom k E :=
    AlgHom.ext fun x ↦ by simp [arithmeticFrobenius]
  have desc (P : (W⁄E).toAffine.Point) : F P = P ↔ P ∈ Set.range B := by
    dsimp only [F]
    rw [fr]
    exact Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange W P
  have inj : Function.Injective B := Affine.Point.map_injective _
  let f : TwoLevel W.toAffine.Point n →+ LinearMap.ker (1 - torsionLevelAction W n (arithmeticFrobenius k E)) :=
    { toFun P := ⟨⟨B P.val, by
        apply AddSubgroup.torsionBy.nsmul_iff.mpr
        exact (B.map_nsmul (2^n) P.val).symm.trans
          ((congrArg B (AddSubgroup.torsionBy.nsmul_iff.mp P.property)).trans B.map_zero)⟩, by
        apply sub_eq_zero.mpr
        exact Subtype.ext ((desc _).mpr ⟨P.val,rfl⟩).symm⟩
      map_zero' := Subtype.ext (Subtype.ext B.map_zero)
      map_add' P Q := Subtype.ext (Subtype.ext (B.map_add P.val Q.val)) }
  apply AddEquiv.ofBijective f
  refine ⟨fun _ _ h ↦ Subtype.ext (inj (congrArg (fun P ↦ P.val.val) h)),?_⟩
  intro P
  have fixed : F P.val.val = P.val.val :=
    (congrArg Subtype.val (sub_eq_zero.mp P.property)).symm
  obtain ⟨Q,hQ⟩ := (desc _).mp fixed
  have tor : (2^n:ℕ) • Q = 0 := by
    apply inj
    rw [map_nsmul,hQ,map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp P.val.property
  exact ⟨⟨Q,AddSubgroup.torsionBy.nsmul_iff.mpr tor⟩,Subtype.ext (Subtype.ext hQ)⟩

/-- The fixed space on geometric two-torsion is nonzero exactly when
the rational point group has even order. -/
theorem nontrivial_modTwo_kernel_iff (W : WeierstrassCurve k) [W.IsElliptic] :
    Nontrivial (LinearMap.ker (1 - torsionLevelAction W 1 (arithmeticFrobenius k E))) ↔ 2 ∣ W.pointCount := by
  classical
  let : Finite W.toAffine.Point := Finite.of_equiv
    (Option {xy : k × k // W.toAffine.Equation xy.1 xy.2}) W.toAffine.pointEquiv.symm
  let := Fintype.ofFinite W.toAffine.Point
  rw [← (rationalTorsionEquivFrobeniusKernel (E:=E) W 1).toEquiv.nontrivial_congr,
    AddSubgroup.nontrivial_iff_exists_ne_zero,pointCount_eq_card_point]
  simp only [AddSubgroup.torsionBy.nsmul_iff,pow_one]
  constructor
  · rintro ⟨P,hP,nP⟩
    exact addOrderOf_eq_prime hP nP ▸ addOrderOf_dvd_natCard P
  · intro even
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card (G:=W.toAffine.Point) 2
      ((Nat.card_eq_fintype_card (α:=W.toAffine.Point)) ▸ even)
    exact ⟨P,(addOrderOf_eq_prime_iff.mp hP).1,(addOrderOf_eq_prime_iff.mp hP).2⟩

private theorem zmodTwo_detect_zero : ∀ a b : ZMod (2^1), (a = 0 ↔ b = 0) → a = b := by decide

/-- The two degree/determinant congruences on the first geometric torsion
layer follow from injectivity of Frobenius and Cauchy's theorem. -/
theorem determinants_modTwo (W : WeierstrassCurve k) [W.IsElliptic] (odd : ringChar k ≠ 2)
    (c : Basis (Fin 2) (ZMod (2^1)) (TwoLevel (W⁄E).toAffine.Point 1)) :
    let M := LinearMap.toMatrix c c (torsionLevelAction W 1 (arithmeticFrobenius k E))
    M.det = Fintype.card k ∧ (1 - M).det = W.pointCount := by
  let F := torsionLevelAction W 1 (arithmeticFrobenius k E)
  have : Fact (2^1).Prime := ⟨by decide⟩
  let : Module.Free (ZMod (2^1)) (TwoLevel (W⁄E).toAffine.Point 1) := Module.Free.of_basis c
  let : Module.Finite (ZMod (2^1)) (TwoLevel (W⁄E).toAffine.Point 1) := Module.Finite.of_basis c
  constructor <;> apply zmodTwo_detect_zero
  · rw [LinearMap.det_toMatrix,LinearMap.det_eq_zero_iff_ker_ne_bot,ZMod.natCast_eq_zero_iff]
    have inj : Function.Injective F := fun x y h ↦ Subtype.ext
      ((Affine.Point.map_injective _) (congrArg Subtype.val h))
    have oddq := FiniteField.odd_card_of_char_ne_two odd
    exact iff_of_false (fun h ↦ h (LinearMap.ker_eq_bot.mpr inj)) (by simpa using (by omega : ¬ 2 ∣ Fintype.card k))
  · rw [← LinearMap.toMatrix_one c,← map_sub,LinearMap.det_toMatrix,LinearMap.det_eq_zero_iff_ker_ne_bot,
      ← Submodule.nontrivial_iff_ne_bot,ZMod.natCast_eq_zero_iff]
    exact nontrivial_modTwo_kernel_iff W

def evaluateLevel (A : Type*) [AddCommGroup A] (n : ℕ) : twoAdicTate A →ₗ[ℤ_[2]] TwoLevel A n :=
  (LinearMap.proj n).comp (twoAdicTate A).subtype

omit [Fintype k] [Algebra.IsAlgebraic k E] in
/-- Reducing the integral matrix modulo 2^n gives the action on
the n-th level in the projected bases. -/
theorem reduce_tate_matrix (W : WeierstrassCurve k) (σ : Gal(E/k)) (n : ℕ)
    (b : Basis (Fin 2) ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point))
    (c : Basis (Fin 2) (ZMod (2^n)) (TwoLevel (W⁄E).toAffine.Point n))
    (project : ∀ i, evaluateLevel _ n (b i) = c i) :
    (PadicInt.toZModPow n).mapMatrix (LinearMap.toMatrix b b (pointTateAction W σ)) =
      LinearMap.toMatrix c c (torsionLevelAction W n σ) := by
  let T := twoAdicTate (W⁄E).toAffine.Point
  let ev := evaluateLevel (W⁄E).toAffine.Point n
  have coords (x : T) : (fun i ↦ PadicInt.toZModPow n (b.repr x i)) = c.equivFun (ev x) := by
    apply c.equivFun.symm_apply_eq.mp
    rw [Basis.equivFun_symm_apply]
    calc
      _ = ∑ i, ev (b.repr x i • b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        change _ = (PadicInt.toZModPow n (b.repr x i)) • ev (b i)
        rw [project i]
      _ = ev x := by rw [← map_sum,b.sum_repr]
  ext i j
  have eq := congrFun (coords (pointTateAction W σ (b j))) i
  rw [Basis.equivFun_apply] at eq
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix_apply]
  rw [← project j]
  exact eq

private theorem trace_from_determinants {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace = 1 + M.det - (1 - M).det := by
  simp only [Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.sub_apply,Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0:Fin 2) ≠ 1),Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0)]
  ring

/-- On the integral dual Tate module the trace of geometric Frobenius
reduces modulo two to the point-count trace of the smooth fibre. -/
theorem geometricDualTrace_modTwo (W : WeierstrassCurve k) [W.IsElliptic] (odd : ringChar k ≠ 2)
    (b : Basis (Fin 2) ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point))
    (c : Basis (Fin 2) (ZMod (2^1)) (TwoLevel (W⁄E).toAffine.Point 1))
    (project : ∀ i, evaluateLevel _ 1 (b i) = c i) :
    PadicInt.toZModPow 1 (LinearMap.trace ℤ_[2] _
      ((pointTateAction W).dual (arithmeticFrobenius k E)⁻¹)) = (W.frobeniusTrace : ZMod (2^1)) := by
  let : Module.Free ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point) := Module.Free.of_basis b
  let : Module.Finite ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point) := Module.Finite.of_basis b
  let σ := arithmeticFrobenius k E
  let M := LinearMap.toMatrix c c (torsionLevelAction W 1 σ)
  have red : PadicInt.toZModPow 1 (LinearMap.toMatrix b b (pointTateAction W σ)).trace = M.trace := by
    dsimp only [M]
    rw [← reduce_tate_matrix W σ 1 b c project]
    simp [Matrix.trace_fin_two]
  obtain ⟨d,e⟩ := determinants_modTwo W odd c
  rw [Representation.dual_apply,inv_inv,LinearMap.trace_transpose',LinearMap.trace_eq_matrix_trace _ b,
    red,trace_from_determinants,d,e]
  simp [frobeniusTrace_def, Nat.card_eq_fintype_card, add_comm]

/-- If the prime-to-characteristic degree/determinant comparison holds
on every actual two-power layer for Fr and 1−Fr, the trace of geometric
Frobenius on the contragredient is the integer q+1−#E(k). This covers
scalar Frobenius as well. -/
theorem geometricDualTrace_of_torsionDeterminants (W : WeierstrassCurve k) [W.IsElliptic]
    (b : Basis (Fin 2) ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point))
    (c : ∀ n, Basis (Fin 2) (ZMod (2^n)) (TwoLevel (W⁄E).toAffine.Point n))
    (project : ∀ n i, evaluateLevel _ n (b i) = c n i)
    (determinants : ∀ n,
      let M := LinearMap.toMatrix (c n) (c n) (torsionLevelAction W n (arithmeticFrobenius k E))
      M.det = Fintype.card k ∧ (1 - M).det =
        ({P : (W⁄E).toAffine.Point | Affine.Point.map (W':=W) (arithmeticFrobenius k E).toAlgHom P = P}.ncard : ZMod (2^n))) :
    LinearMap.trace Coeff _ ((extendIntegral (pointTateAction W)).dual (arithmeticFrobenius k E)⁻¹) =
      (W.frobeniusTrace : Coeff) := by
  let σ := arithmeticFrobenius k E
  let A := LinearMap.toMatrix b b (pointTateAction W σ)
  have trace : A.trace = (W.frobeniusTrace : ℤ_[2]) := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have bound := determinants n
    let B := LinearMap.toMatrix (c n) (c n) (torsionLevelAction W n σ)
    change B.det = _ ∧ (1-B).det = _ at bound
    have eq : (PadicInt.toZModPow n) A.trace = B.trace := by
      dsimp only [B]
      rw [← reduce_tate_matrix W σ n b (c n) (project n)]
      simp [A,Matrix.trace_fin_two]
    rw [eq,trace_from_determinants,bound.1,bound.2,frobenius_fixedCount]
    simp [frobeniusTrace_def, Nat.card_eq_fintype_card, add_comm]
  have : Module.Free ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point) := Module.Free.of_basis b
  have : Module.Finite ℤ_[2] (twoAdicTate (W⁄E).toAffine.Point) := Module.Finite.of_basis b
  rw [Representation.dual_apply,inv_inv,LinearMap.trace_transpose']
  change LinearMap.trace Coeff _ ((pointTateAction W σ).baseChange Coeff) = _
  rw [LinearMap.trace_baseChange,LinearMap.trace_eq_matrix_trace _ b,trace,map_intCast]

end DimensionGrowth.EllipticArtinSchreier
