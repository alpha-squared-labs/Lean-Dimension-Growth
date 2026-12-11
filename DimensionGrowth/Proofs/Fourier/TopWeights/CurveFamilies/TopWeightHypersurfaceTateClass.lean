/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightScalarPointCount
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightRankOneHypersurface
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalParameterPoints

/-! The Tate root on the End system of an absolutely irreducible affine
parameter hypersurface follows from its point counts over finite extensions. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type} [Field k] [Fintype k] {u : ℕ} (P : Poly k (u+2))
local notation "I" => Ideal.span ({P} : Set (Poly k (u+2)))
local notation "Coord" => Localization.Away (Ideal.Quotient.mk (I) 1)
local notation "f" => Spec.algebraMap k (Coord)

omit [Fintype k] in
/-- Field-valued points of the project's principal chart for the hypersurface
(P=0, 1≠0) are all zeros of the given polynomial after scalar extension. -/
theorem hypersurfaceChart_card (L : Type) [Field L] [Algebra k L] :
    Nat.card (fieldValuedPoints (f) L) = ({z | eval z (map (algebraMap k L) P) = 0} : Set _).ncard := by
  let e := (Spec.homEquivAlgHom (R := k) (A := (Coord)) (B := L)).trans
    (Deligne.principalPolynomialPointsEquiv (L:=L) (I) 1)
  apply Nat.card_congr (e.trans (Equiv.subtypeEquivRight (fun z ↦ ?_)))
  simp only [map_one,Set.mem_ofPred_eq]
  rw [and_iff_left (one_ne_zero : (1 : L) ≠ 0)]
  rw [← MvPolynomial.eval₂_eq_eval_map,←aeval_def]
  change (I) ≤ RingHom.ker (aeval (R:=k) z).toRingHom ↔ _
  exact (RingHom.ker (aeval (R:=k) z).toRingHom).span_singleton_le_iff_mem

/-- In every finite extension of the original field, the project chart has a
single leading term of dimension u+1 and a strictly smaller exponential error. -/
theorem hypersurfaceChart_powerError (deg : 2 ≤ P.totalDegree) (irr : Irreducible (geometric P)) :
    ∃ C ≥ (0:ℝ), ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] (m : ℕ),
      Module.finrank k L = m →
      ‖(Nat.card (fieldValuedPoints (f) L) : ℂ) - (((Fintype.card k : ℂ)^(u+1))^m)‖ ≤
        C*(((Fintype.card k : ℝ)^u * Real.sqrt (Fintype.card k))^m) := by
  obtain ⟨C,nonneg,estimate⟩ := Marmon.integralAffineHypersurface_count u P.totalDegree deg
  refine ⟨C,nonneg,fun L _ _ _ m rank ↦ ?_⟩
  let j : L →ₐ[k] Alg k := IsAlgClosed.lift
  let E : TopWeightExtension k := {carrier := L,embedding := j}
  obtain ⟨irrL,degL,_⟩ := topWeight_hypersurfaceGrid P irr E
  have bound := estimate L (map (algebraMap k L) P) degL irrL
  let q : ℝ := Fintype.card k
  have card : residueSize L = q^m := by
    change (Fintype.card L : ℝ) = (Fintype.card k : ℝ)^m
    exact_mod_cast ((Module.card_eq_pow_finrank (K:=k) (V:=L)).trans (congrArg (Fintype.card k ^ ·) rank))
  have qpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have sqrtPow : Real.sqrt (q^m) = (Real.sqrt q)^m := by
    apply (Real.sqrt_eq_iff_eq_sq (pow_nonneg qpos.le _) (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
    rw [←pow_mul,Nat.mul_comm, pow_mul,Real.sq_sqrt qpos.le]
  rw [hypersurfaceChart_card P L]
  let points := ({z | eval z (map (algebraMap k L) P) = 0} : Set _).ncard
  change ‖((points : ℝ) : ℂ) - ((q:ℂ)^(u+1))^m‖ ≤ _
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |((_ : ℕ):ℝ) - (residueSize L)^(u+1)| ≤ _ at bound
  rw [card,sqrtPow] at bound
  rw [mul_pow]
  simpa only [←pow_mul,Nat.mul_comm,mul_assoc] using bound

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  (π : U.obj ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]

/-- On any smooth connected arithmetic model of the given affine hypersurface
the actual E-linear H_c^(2u+2)(End ρ) contains the Tate root in each embedding. -/
theorem hypersurfaceChart_endTateRoot (deg : 2 ≤ P.totalDegree) (irr : Irreducible (geometric P))
    [SmoothOfRelativeDimension (u+1) π]
    (e : U.obj ≅ Spec (.of (Coord))) (overBase : e.hom ≫ (f) = π)
    (j : CompactificationOf (Over.mk π)) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep b ρ)) (pos : 0 < r) (θ : E →+* ℂ) :
    let T := kroneckerRepresentation (contragredient ρ) ρ
    let ctT := continuous_restrictScalarsRep_kroneckerRepresentation b
      (continuous_restrictScalarsRep_contragredient b ct) ct
    (Fintype.card k : ℂ)^(u+1) ∈ (coefficientCompactPolynomial B U π j p n card hp x E b T ctT θ (2*(u+1):ℕ)).roots := by
  obtain ⟨C,nonneg,count⟩ := hypersurfaceChart_powerError P deg irr
  let q : ℝ := Fintype.card k
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := k)
  have hpos : 0 < q := zero_lt_one.trans hq
  have : Nonempty U.obj := ConnectedSpace.toNonempty
  have dim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (u+1) π).le
  exact coefficientEnd_tateRoot_of_pointCountModel B U π j p n card hp x (f) e overBase (u+1) dim
    (mul_pos (pow_pos hpos u) (Real.sqrt_pos.mpr hpos)) nonneg
    (by rw [pow_succ]; exact mul_lt_mul_of_pos_left ((Real.sqrt_lt' hpos).mpr (by nlinarith)) (pow_pos hpos u))
    0 (fun L _ _ _ m _ _ rank ↦ count L m rank) E b ρ ct pos θ

end DimensionGrowth
