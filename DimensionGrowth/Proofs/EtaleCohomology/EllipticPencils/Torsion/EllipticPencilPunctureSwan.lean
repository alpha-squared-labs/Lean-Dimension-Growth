/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk

/-! The Swan conductor of the generic twist at the actual geometric
punctures of the fixed-square pencil. A finite parameter a is assigned
the valuation of X − a, and [1:0] the pole of X. -/

@[expose] public noncomputable section
open Module Polynomial MeasureTheory
open scoped Classical WithZero TensorProduct ENNReal
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier KloostermanPolynomialCover

variable {K : Type} [Field K]

def affineParameterPrime (a : K) : IsDedekindDomain.HeightOneSpectrum K[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (irreducible_X_sub_C a).prime
  ne_bot := fun eq ↦ X_sub_C_ne_zero a (Ideal.span_singleton_eq_bot.mp eq)

abbrev affineParameterPoint (a : K) : Point K 2 :=
  Projectivization.mk K ![a,1] (fun h ↦ one_ne_zero (congrFun h 1))

private theorem affine_ne_infinity (a : K) : affineParameterPoint a ≠ kloostermanInfinity K := by
  intro eq
  obtain ⟨c,h⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp eq
  have atOne := congrFun h 1
  simp at atOne

/-- The normalized geometric place of the rational function field belonging
to a projective parameter. The finite chart is t = x₀/x₁. -/
def parameterPlace (x : Point K 2) : Valuation (RatFunc K) ℤᵐ⁰ :=
  if x = kloostermanInfinity K then infinity K
  else (affineParameterPrime (x.rep 0 / x.rep 1)).valuation (RatFunc K)

theorem parameterPlace_atInfinity : parameterPlace (kloostermanInfinity K) = infinity K := by
  rw [parameterPlace,ite_eq_left rfl]

theorem parameterPlace_atAffine (a : K) :
    parameterPlace (affineParameterPoint a) = (affineParameterPrime a).valuation (RatFunc K) := by
  rw [parameterPlace,ite_eq_right (affine_ne_infinity a)]
  obtain ⟨c,h⟩ := Projectivization.exists_smul_eq_mk_rep K ![a,1] (fun e ↦ one_ne_zero (congrFun e 1))
  have rep : (affineParameterPoint a).rep = c • ![a,1] := h.symm
  rw [rep]
  simp [Pi.smul_apply,Units.smul_def]

theorem parameterPlace_surjective (x : Point K 2) : Function.Surjective (parameterPlace x) := by
  unfold parameterPlace
  split
  · exact infinity_surjective
  · exact IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _

instance (x : Point K 2) : (parameterPlace x).IsTrivialOn K := by
  unfold parameterPlace
  split <;> infer_instance

theorem parameterPlace_isInfinity (x : Point K 2) :
    (parameterPlace x).IsEquiv (infinity K) ↔ x = kloostermanInfinity K := by
  by_cases eq : x = kloostermanInfinity K
  · subst x
    simp only [parameterPlace_atInfinity, Valuation.IsEquiv.refl]
  · rw [parameterPlace,ite_eq_right eq,iff_false_intro eq,iff_false]
    intro v
    have integral : (affineParameterPrime (x.rep 0 / x.rep 1)).valuation (RatFunc K) RatFunc.X ≤ 1 := by
      simpa only [RatFunc.algebraMap_X] using (affineParameterPrime (x.rep 0 / x.rep 1)).valuation_le_one (K := RatFunc K) X
    have bound := (Valuation.isEquiv_iff_val_le_one.mp v).mp integral
    simp [infinity,RatFunc.inftyValuation.X,← WithZero.exp_zero] at bound

/-- Fix one prolongation to the actual geometric generic point at each
projective parameter. The conductor bound applies to all such choices. -/
def extendedParameterPlace (x : Point K 2) : ValuationSubring (GenericPoint K) :=
  (existsProlongation (E := GenericPoint K) (parameterPlace x).valuationSubring).choose

theorem extendedParameterPlace_over (x : Point K 2) :
    (extendedParameterPlace x).comap (algebraMap (RatFunc K) (GenericPoint K)) = (parameterPlace x).valuationSubring :=
  (existsProlongation (E := GenericPoint K) (parameterPlace x).valuationSubring).choose_spec

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
  {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- Local wild contributions for the actual Tate dual, indexed by the
same projective punctures as the compact-support calculation. -/
def pencilSwan (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {z : GenericPoint (Alg k)}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
    (x : Point (Alg k) 2) : ℝ≥0∞ :=
  upperSwan (extendedParameterPlace x) (coefficientTwist (extendIntegral
    (curveTateAction (fixedSquareGenericCurve m d e))).dual (ArtinSchreierTwist.character (twoAdicLift ι ψ) root))

theorem pencilSwan_point (large : 3 < p) (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) {z : GenericPoint (Alg k)}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
    (x : Point (Alg k) 2) :
    pencilSwan m d e ι ψ root x ≤ if x = kloostermanInfinity (Alg k) then 2 else 0 := by
  have h := additiveTwistedTate_swan large m d e ι ψ nt root (parameterPlace x)
    (parameterPlace_surjective x) (extendedParameterPlace x) (extendedParameterPlace_over x)
  dsimp only at h
  simpa only [pencilSwan,parameterPlace_isInfinity] using h

/-- GOS sums over distinct geometric punctures, even for a multiple
discriminant root. All finite terms vanish and the total is at most two. -/
theorem pencilSwan_sum (large : 3 < p) (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) {z : GenericPoint (Alg k)}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X) :
    ∑ x ∈ kloostermanPunctures (fixedSquareDiscriminant m d e), pencilSwan m d e ι ψ root x ≤ 2 := by
  refine (Finset.sum_le_sum (fun x _ ↦ pencilSwan_point large m d e ι ψ nt root x)).trans ?_
  simp [kloostermanPunctures]

end DimensionGrowth.FixedSquareEllipticOpen

namespace DimensionGrowth
open EllipticArtinSchreier FixedSquareEllipticOpen

/-- The compact-support estimate with the local ramification estimates
discharged. GOS uses the Swan conductor of the very same geometric Tate
dual at each puncture, with its finite-field Artin–Schreier character. -/
theorem fiveTernary_ellipticTrace_of_swanComparison
    {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p)
    (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    {z : GenericPoint (Alg k)}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
    (H : EtaleData) (L : H.curveSystem k (kloostermanPunctures (fixedSquareDiscriminant m d e)))
    (rank : H.curveRank L = Module.finrank Coeff (Module.Dual Coeff (Coeff ⊗[ℤ_[2]] curveTate (fixedSquareGenericCurve m d e))))
    (h₀ : H.curveCompactRank L 0 = 0)
    (duality : H.curveCompactRank L 2 = Module.finrank Coeff
      (coefficientTwist (extendIntegral (curveTateAction (fixedSquareGenericCurve m d e))).dual
        (ArtinSchreierTwist.character (twoAdicLift ι ψ) root)).Coinvariants)
    (gos : (H.curveCompactRank L 0:ℤ) - H.curveCompactRank L 1 + H.curveCompactRank L 2 =
      (H.curveRank L:ℤ) * (2 - (kloostermanPunctures (fixedSquareDiscriminant m d e)).card) -
        ∑ x, (H.swan L x:ℤ))
    (swan : ∀ x, (H.swan L x : ℝ≥0∞) = pencilSwan m d e ι ψ root x.val)
    (α : Fin 3 → Multiset ℂ) (ranks : ∀ i, (α i).card = H.curveCompactRank L i.val)
    (trace : (∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
        ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ)) =
      (α 0).sum - (α 1).sum + (α 2).sum)
    (weight : ∀ μ ∈ α 1, ‖μ‖ ≤ residueSize k) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ)‖ ≤ 16 * residueSize k := by
  have finite (x) (hx : x.val ≠ kloostermanInfinity (Alg k)) : H.swan L x = 0 := by
    have b := pencilSwan_point large m d e ι ψ nt root x.val
    rw [← swan x,ite_eq_right hx] at b
    exact Nat.le_zero.mp ((Nat.cast_le (α := ℝ≥0∞)).mp (by simpa only [Nat.cast_zero] using b))
  have infinite (x) (hx : x.val = kloostermanInfinity (Alg k)) : H.swan L x ≤ 2 := by
    have b := pencilSwan_point large m d e ι ψ nt root x.val
    rw [← swan x,ite_eq_left hx] at b
    exact_mod_cast b
  simpa only [twoAdicLift_apply] using fiveTernary_ellipticCurveTrace large m d e
    (twoAdicLift ι ψ) (twoAdicLift_ne_one ι nt) ι z root H L
    (rank.trans (geometricGeneric_ranks m d e).2.2) h₀ duality gos finite infinite α ranks
    (by simpa only [twoAdicLift_apply] using trace) weight

end DimensionGrowth
