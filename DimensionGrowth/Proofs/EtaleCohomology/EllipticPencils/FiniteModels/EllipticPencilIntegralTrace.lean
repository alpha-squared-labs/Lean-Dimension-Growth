/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilFrobeniusComparisons
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.FiniteProjectiveTrace
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralSecond
public import Mathlib.RepresentationTheory.Maschke

/-! A finite projective first cohomology module over the integral additive
group ring, and a single group-ring trace before choosing any character. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct Ring
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients

/-- Averaging a lift along a surjection preserves the lifting equation.
The group order must be a unit in the base ring. -/
private theorem projective_over_groupRing {R G P : Type} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup P] [Module (MonoidAlgebra R G) P] [Module R P]
    [IsScalarTower R (MonoidAlgebra R G) P] [Module.Projective R P]
    (orderUnit : IsUnit (Nat.card G : R)) : Module.Projective (MonoidAlgebra R G) P := by
  let A := MonoidAlgebra R G
  apply Module.Projective.of_lifting_property
  intro M N _ _ _ _ f g sur
  let : Module R M := Module.compHom M (algebraMap R A)
  let : Module R N := Module.compHom N (algebraMap R A)
  let := IsScalarTower.of_compHom R A M
  let := IsScalarTower.of_compHom R A N
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (f.restrictScalars R) (g.restrictScalars R) sur
  refine ⟨s.equivariantProjection G, LinearMap.ext fun x ↦ ?_⟩
  change f (s.equivariantProjection G x) = g x
  have lift (y : P) : f (s y) = g y := DFunLike.congr_fun hs y
  rw [LinearMap.equivariantProjection_apply, ← LinearMap.restrictScalars_apply R f, map_smul, map_sum]
  simp only [LinearMap.restrictScalars_apply, LinearMap.conjugate_apply, map_smul, lift,
    ← mul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def,
    one_smul, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
    Fintype.card_eq_nat_card, Ring.inverse_mul_cancel _ orderUnit]

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Λ" => Integral k
local notation "D" => arithmeticCompactDiagram m d e 1
local notation "L" => ↑(limit D)
local notation "Φ" => (lim.map (arithmeticCompactTowerFrobenius m d e 1)).hom

/-- Finite projectivity retains the additive action of the residue field.
It holds simultaneously on all character components of the integral lattice. -/
theorem arithmeticCompactFirst_groupRing_projective : Module.Finite Λ L ∧ Module.Projective Λ L := by
  let : Module ℤ_[2] L := Module.compHom L (algebraMap ℤ_[2] Λ)
  let := IsScalarTower.of_compHom ℤ_[2] Λ L
  obtain ⟨fin, free⟩ := arithmeticCompactFirst_finiteFree m d e
  have : Module.Finite ℤ_[2] L := fin
  have : Module.Free ℤ_[2] L := free
  have odd : ringChar k ≠ 2 := by
    intro h
    have : CharP k 2 := ringChar.of_eq h
    exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)
  have orderUnit : IsUnit (Nat.card (Multiplicative k) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    change Nat.Coprime 2 (Nat.card k)
    rw [Nat.card_eq_fintype_card,Nat.coprime_two_left,Nat.odd_iff]
    exact FiniteField.odd_card_of_char_ne_two odd
  exact ⟨Module.Finite.of_restrictScalars_finite ℤ_[2] Λ L,projective_over_groupRing orderUnit⟩

local instance firstFinite : Module.Finite Λ L := (arithmeticCompactFirst_groupRing_projective m d e).1
local instance firstProjective : Module.Projective Λ L := (arithmeticCompactFirst_groupRing_projective m d e).2

/-- The integral Frobenius trace before choosing a character. -/
def arithmeticCompactFirst_integralTrace : Λ := FiniteProjectiveTrace.value (R := Λ) (M := L) Φ

theorem arithmeticCompactFirst_specializeTrace (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    LinearMap.trace Coeff _ (arithmeticCompactFrobenius m d e ι ψ 1) =
      specialize k ι ψ (arithmeticCompactFirst_integralTrace m d e) := by
  let := (specialize k ι ψ).toAlgebra
  have : Module.Free Coeff (Coeff ⊗[Λ] L) := Module.Free.of_divisionRing Coeff _
  exact (FiniteProjectiveTrace.value_of_free (R := Coeff) (M := Coeff ⊗[Λ] L)
    ((Φ : Module.End Λ L).baseChange Coeff)).symm.trans
    (FiniteProjectiveTrace.value_baseChange (M := L) Coeff Φ)

open EtaleCompactSections Opposite
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "H" => arithmeticPullback (pencilLineProjection k) AddCommGrpCat ⋙ Sheaf.functorH.{0} _ 1
local notation "G" n:arg => (extensionByZero (C).j (Level k n)).obj (torsionTwistedDual m d e n k)

/-- The finite-precision group with its native coefficient ring. -/
abbrev arithmeticFirstLevelModule (n : ℕ) := realizedModule (H) (G n)

local notation "S" n:arg => Level k n
local notation "V" n:arg => arithmeticFirstLevelModule m d e n
local notation "π" n:arg => limit.π D (op n)
local instance levelAlgebra (n : ℕ) : Algebra Λ (S n) := (modPow k n).toAlgebra
local instance levelRestriction (n : ℕ) : Module Λ (V n) := Module.compHom (V n) (modPow k n)
local instance levelScalarTower (n : ℕ) : IsScalarTower Λ (S n) (V n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

omit [Fintype k] [NeZero (2:k)] [NeZero (3:k)] in
theorem modPow_surjective (n : ℕ) : Function.Surjective (modPow k n) := by
  intro w
  have onto : Function.Surjective (PadicInt.toZModPow (p := 2) n) :=
    fun a ↦ ⟨a.val, (map_natCast _ _).trans (ZMod.natCast_zmod_val a)⟩
  obtain ⟨x,hx⟩ := Finsupp.mapRange_surjective _ (map_zero _) onto w.coeff
  exact ⟨MonoidAlgebra.ofCoeff x,MonoidAlgebra.coeff_injective hx⟩

theorem oneTensor_surjective (n : ℕ) :
    Function.Surjective (fun x : L ↦ (1 : S n) ⊗ₜ[Λ] x) := by
  intro v
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,TensorProduct.tmul_add ..⟩
  | tmul a x =>
    obtain ⟨r,rfl⟩ := modPow_surjective (k := k) n a
    exact ⟨r • x, by
      change (1 : S n) ⊗ₜ[Λ] (r • x) = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl⟩

/-- Scalar extension from the integral group ring to its actual precision
ring recovers finite cohomology, including the precision-zero group. -/
def arithmeticFirstLevelEquiv (n : ℕ) : (S n ⊗[Λ] L) ≃ₗ[S n] V n := by
  let projection : L →ₗ[Λ] V n := (π n).hom
  let ev : S n ⊗[Λ] L →ₗ[S n] V n := projection.liftBaseChange (S n)
  apply LinearEquiv.ofBijective ev
  constructor
  · apply (injective_iff_map_eq_zero (f := ev)).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := oneTensor_surjective m d e n x
    change (1 : S n) • projection y = 0 at hx
    rw [one_smul] at hx
    obtain ⟨v,rfl⟩ := (arithmeticCompactFirst_projection_kernel m d e n y).mp hx
    have z : ((2^n : ℕ) : S n) = 0 := by
      simpa only [map_natCast,map_zero] using
        congrArg (algebraMap (ZMod (2^n)) (S n)) (ZMod.natCast_self (2^n))
    change (1 : S n) ⊗ₜ[Λ] ((2^n : ℕ) • v) = 0
    rw [TensorProduct.tmul_smul,← Nat.cast_smul_eq_nsmul (S n),z,zero_smul]
  · intro x
    obtain ⟨y,hy⟩ := arithmeticCompactFirst_surjective m d e n x
    exact ⟨1 ⊗ₜ y,(one_smul (S n) (projection y)).trans hy⟩

@[simp] theorem arithmeticFirstLevelEquiv_one (n : ℕ) (x : L) :
    arithmeticFirstLevelEquiv m d e n (1 ⊗ₜ x) = (π n) x := by
  let projection : L →ₗ[Λ] V n := (π n).hom
  exact one_smul (S n) (projection x)

abbrev arithmeticFirstLevelAction (n : ℕ) : Module.End (S n) (V n) :=
  realizedModuleAction (H)
    (deckCohomology (pencilLineProjection k) (pencilLineConstantIso (geometricConstantFrobenius k))
      (pencilLineConstantIso_projection (geometricConstantFrobenius k)) 1) (G n)

theorem arithmeticFirstLevelEquiv_frobenius (n : ℕ) :
    (arithmeticFirstLevelEquiv m d e n).conj ((Φ : Module.End Λ L).baseChange (S n)) =
      arithmeticFirstLevelAction m d e n := by
  let h := arithmeticFirstLevelEquiv m d e n
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := arithmeticCompactFirst_surjective m d e n y
  change h (((Φ : Module.End Λ L).baseChange (S n)) (h.symm ((π n) x))) = _
  have inv : h.symm ((π n) x) = (1 : S n) ⊗ₜ[Λ] x := by
    apply h.injective
    rw [h.apply_symm_apply]
    exact (arithmeticFirstLevelEquiv_one m d e n x).symm
  rw [inv,LinearMap.baseChange_tmul]
  change arithmeticFirstLevelEquiv m d e n (1 ⊗ₜ (Φ x)) = _
  rw [arithmeticFirstLevelEquiv_one]
  exact ConcreteCategory.congr_hom (arithmeticCompactFrobenius_projection m d e 1 n) x

local instance levelFinite (n : ℕ) : Module.Finite (S n) (V n) :=
  Module.Finite.equiv (arithmeticFirstLevelEquiv m d e n)
local instance levelProjective (n : ℕ) : Module.Projective (S n) (V n) :=
  Module.Projective.of_equiv' (arithmeticFirstLevelEquiv m d e n)

/-- The projective trace of the actual geometric Frobenius on first
cohomology with its native finite group-ring coefficients. -/
def arithmeticFirstLevelTrace (n : ℕ) : S n :=
  FiniteProjectiveTrace.value (M := V n) (arithmeticFirstLevelAction m d e n)

theorem arithmeticCompactFirst_reduceTrace (n : ℕ) :
    arithmeticFirstLevelTrace m d e n = modPow k n (arithmeticCompactFirst_integralTrace m d e) := by
  unfold arithmeticFirstLevelTrace
  rw [← arithmeticFirstLevelEquiv_frobenius]
  exact (FiniteProjectiveTrace.value_conj (arithmeticFirstLevelEquiv m d e n) _).trans
    (FiniteProjectiveTrace.value_baseChange (M := L) (S n) Φ)

open WeierstrassCurve

/-- The point-side trace in the integral group ring. Each coefficient is
the usual integer Frobenius trace at one smooth parameter. -/
def integralEllipticPointSum : Λ :=
  ∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
    universal k ℤ_[2] t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : Λ)

theorem integralEllipticPointSum_specialize (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := Fintype.ofFinite (fieldPoints m d e k)
    ι (specialize k ι ψ (integralEllipticPointSum m d e)) =
      ∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x := by
  let := Fintype.ofFinite (fieldPoints m d e k)
  have odd : ringChar k ≠ 2 := by
    intro h
    have : CharP k 2 := ringChar.of_eq h
    exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)
  simp only [integralEllipticPointSum,map_sum,map_mul,map_intCast,specialize_universal,twoAdicLift_apply,
    rationalDeckTrace_eq]
  simpa only [Algebra.algebraMap_self_apply,Algebra.trace_self_apply] using
    (fieldPointDualGerm_traceSum m d e k ι ψ odd).symm

/-- The integral trace identity is equivalent to its finite-level forms.
Each comparison on the right uses the native finite cohomology and an explicit
weighted sum of point counts, before the choice of an additive character. -/
theorem integralTrace_iff_finiteTrace :
    integralEllipticPointSum m d e = -arithmeticCompactFirst_integralTrace m d e ↔
      ∀ n, (∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
        universal k (ZMod (2^n)) t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : S n)) =
          -arithmeticFirstLevelTrace m d e n := by
  have atLevel (n : ℕ) : modPow k n (integralEllipticPointSum m d e) =
      ∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
        universal k (ZMod (2^n)) t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : S n) := by
    simp only [integralEllipticPointSum,modPow,map_sum,map_mul,map_intCast,change_universal]
  simp_rw [← atLevel, arithmeticCompactFirst_reduceTrace, ← map_neg]
  exact ⟨fun h n ↦ congrArg (modPow k n) h,modPow_ext k⟩

/-- A single integral trace formula implies the global trace comparison of
every original character and every coefficient embedding. -/
theorem rationalDeckTrace_sum_of_integralTrace
    (trace : integralEllipticPointSum m d e = -arithmeticCompactFirst_integralTrace m d e)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := Fintype.ofFinite (fieldPoints m d e k)
    (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
      -ι (LinearMap.trace Coeff _ (arithmeticCompactFrobenius m d e ι ψ 1)) := by
  let := Fintype.ofFinite (fieldPoints m d e k)
  rw [← integralEllipticPointSum_specialize, trace, map_neg, map_neg, arithmeticCompactFirst_specializeTrace]

end DimensionGrowth.FixedSquareEllipticOpen
