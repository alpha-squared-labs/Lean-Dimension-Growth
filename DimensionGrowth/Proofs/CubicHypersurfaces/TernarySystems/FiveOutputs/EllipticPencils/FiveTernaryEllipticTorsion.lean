/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionSheaf
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticCurveTrace
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticCompatibleTateBases

/-! The primitive torsion sheaves for the original pencil on the
degree-eight discriminant open. Their stalks use the original
specialized Weierstrass equation, including after extending constants. -/

@[expose] public noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical WeierstrassCurve TensorProduct
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier (Coeff)

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)

theorem discriminant_ne_zero : fixedSquareDiscriminant m d e ≠ 0 := by
  intro h
  have eq := fixedSquareDiscriminant_degree m d e
  simp [h] at eq

instance : IsDomain (Ring m d e) := Localization.Away.isDomain (discriminant_ne_zero m d e)

def halfScalar : Ring m d e := algebraMap k (Ring m d e) (2:k)⁻¹

theorem halfScalar_spec : 2 * halfScalar m d e = 1 := by
  simpa only [halfScalar, map_mul, map_ofNat, map_one] using
    congrArg (algebraMap k (Ring m d e)) (mul_inv_cancel₀ (NeZero.ne (2:k)))

local notation "W" => equation m d e

theorem normalized : W = curve (W).a₂ (W).a₄ (W).a₆ := by
  ext <;> first | rfl | simp [equation, WeierstrassCurve.map, QuarticDoubleCover.curve, curve]

instance normalizedElliptic : (curve (W).a₂ (W).a₄ (W).a₆).IsElliptic := by
  rw [←normalized]; infer_instance

def torsionSheaf (n : ℕ) : Sheaf (Scheme.smallEtaleTopology (Spec (.of (Ring m d e)))) Type :=
  EllipticHalving.primitiveSheaf (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e) (halfScalar_spec m d e)
    (normalizedElliptic m d e) n

variable {Ω : Type} [Field Ω] [DecidableEq Ω] [IsSepClosed Ω] [NeZero (2:Ω)]

/-- Any parameter where the specialized equation is smooth, over a
separably closed extension, gives the true stalk at that geometric
point. This applies at closed points and at a transcendental parameter. -/
def torsionStalk (ι : k →+* Ω) (t : Ω) (f : Ring m d e →+* Ω)
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom ι t) (n : ℕ) :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).sheafFiber.obj (torsionSheaf m d e n) ≃
      {Q : (fixedSquareDoubleCover (ι m) (ι d) (ι e) t).curve.toAffine.Point //
        (2^(n+1):ℕ) • Q = 0 ∧ (2^n:ℕ) • Q ≠ 0} := by
  have eq := fibre m d e ι t f over
  have model : (fixedSquareDoubleCover (ι m) (ι d) (ι e) t).curve =
      curve (f (W).a₂) (f (W).a₄) (f (W).a₆) := by
    calc
      _ = (W).map f := eq.symm
      _ = (curve (W).a₂ (W).a₄ (W).a₆).map f := congrArg (·.map f) (normalized m d e)
      _ = _ := EllipticHalving.map_curve ..
  rw [model]
  exact EllipticHalving.primitiveStalk _ _ _ _ (halfScalar_spec m d e) (normalizedElliptic m d e) f n

/-- The generic parameter lies in exactly the same open. -/
theorem geometricGeneric_elliptic : (fixedSquareGenericCurve m d e).IsElliptic := by
  let E := Alg k
  let φ := algebraMap k E
  let L := RatFunc E
  let j := algebraMap (Polynomial E) L
  let h := j.comp (mapRingHom φ)
  have inj : Function.Injective h := (IsFractionRing.injective (Polynomial E) L).comp
    (Polynomial.map_injective _ φ.injective)
  have good : (fixedSquareDiscriminant m d e) ≠ 0 := discriminant_ne_zero m d e
  have u : IsUnit (h (fixedSquareDiscriminant m d e)) := isUnit_iff_ne_zero.mpr (fun z ↦ good (inj (z.trans h.map_zero.symm)))
  let ι := RatFunc.C.comp φ
  have comp : h = eval₂RingHom ι RatFunc.X := by
    ext
    · simp [h, j, ι, L, RatFunc.algebraMap_C]
    · simp [h, j, L, RatFunc.algebraMap_X]
  exact (factors_iff m d e ι RatFunc.X).mp ⟨IsLocalization.Away.lift _ u,
    (IsLocalization.Away.lift_comp _ u).trans comp⟩

/-- The ranks on the geometric generic point in the compact-support
duality calculation, for the specified pencil and its specified dual. -/
theorem geometricGeneric_ranks :
    let T := EllipticArtinSchreier.curveTate (fixedSquareGenericCurve m d e)
    Module.finrank ℤ_[2] T = 2 ∧
      Module.finrank Coeff (Coeff ⊗[ℤ_[2]] T) = 2 ∧
      Module.finrank Coeff (Module.Dual Coeff (Coeff ⊗[ℤ_[2]] T)) = 2 := by
  let φ := (RatFunc.C (K := Alg k)).comp (algebraMap k (Alg k))
  let ι := (algebraMap (RatFunc (Alg k)) (EllipticArtinSchreier.GenericPoint (Alg k))).comp φ
  have : NeZero (2 : EllipticArtinSchreier.GenericPoint (Alg k)) :=
    ⟨fun h ↦ NeZero.ne (2 : k) (ι.injective (by simpa only [map_ofNat, map_zero] using h))⟩
  have := geometricGeneric_elliptic m d e
  exact EllipticArtinSchreier.baseChange_tate_ranks
    (E := EllipticArtinSchreier.GenericPoint (Alg k)) (fixedSquareGenericCurve m d e) ⟨rfl,rfl⟩

end DimensionGrowth.FixedSquareEllipticOpen
