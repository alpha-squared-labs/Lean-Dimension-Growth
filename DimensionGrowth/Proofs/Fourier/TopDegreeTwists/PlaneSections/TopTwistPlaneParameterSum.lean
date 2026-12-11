/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneParameter
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCover
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The second-coordinate sum on the finite étale parameter open differs
from the full sum by a uniformly bounded error over the original field. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial
namespace DimensionGrowth.PlanePhaseCover
variable {K L : Type} [Field K] [Field L]

def mask (G : Poly K 2) : Poly K 2 :=
  rename (fun _ : Fin 1 ↦ (1 : Fin 2))
    ((uniqueAlgEquiv K (Fin 1)).symm (denominator (iterated K G)))

def locus (G : Poly K 2) : Set (Vec K 2) := affinePlaneZeros G \ affinePlaneZeros (mask G)

theorem mask_eval (G : Poly K 2) (x : Vec K 2) :
    eval x (mask G) = (denominator (iterated K G)).eval (x 1) := by
  rw [mask, eval_rename]
  exact eval₂_const_uniqueAlgEquiv_symm

private theorem iterated_map (φ : K →+* L) (G : Poly K 2) :
    iterated L (map φ G) = (iterated K G).map (Polynomial.mapRingHom φ) := by
  let h := (iterated L).toRingHom.comp (map φ)
  let u := (Polynomial.mapRingHom (Polynomial.mapRingHom φ)).comp (iterated K).toRingHom
  have eq : h = u := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [h,u,iterated_const]
    · intro i; fin_cases i
      · simp [h,u,iterated_first]
      · simp [h,u,iterated_last]
  exact DFunLike.congr_fun eq G

theorem denominator_map (φ : K →+* L) (G : Poly K 2) :
    denominator (iterated L (map φ G)) = (denominator (iterated K G)).map φ := by
  have inj : Function.Injective (Polynomial.mapRingHom φ) := Polynomial.map_injective φ φ.injective
  rw [iterated_map]
  simp only [denominator, Polynomial.leadingCoeff_map_of_injective inj,
    Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective inj,
    Polynomial.map_mul]
  congr 1
  rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
  rfl

theorem mask_degree (G : Poly K 2) : (mask G).totalDegree ≤ (2*G.totalDegree+1)*G.totalDegree := by
  apply (totalDegree_rename_le ..).trans
  rw [scalarPolynomial_degree]
  exact denominator_degree G

theorem locus_baseChange (φ : K →+* L) (G : Poly K 2) (x : Vec L 2) :
    x∈locus (map φ G) ↔ eval x (map φ G)=0 ∧
      ((denominator (iterated K G)).map φ).eval (x 1) ≠ 0 := by
  change (_ ∧ eval x (mask (map φ G)) ≠ 0) ↔ _
  rw [mask_eval,denominator_map]
  rfl

private theorem exceptional_finite (G : Poly K 2) (nz : denominator (iterated K G) ≠ 0)
    (fibres : planePhaseFinite (affinePlaneZeros G)) :
    (affinePlaneZeros G ∩ affinePlaneZeros (mask G)).Finite := by
  have small := (Polynomial.finite_setOfPred_isRoot nz).biUnion (fun y _ ↦ fibres y)
  apply small.subset
  rintro x ⟨onCurve, bad⟩
  refine Set.mem_iUnion₂.mpr ⟨x 1, ?_, onCurve, rfl⟩
  exact (mask_eval G x).symm.trans bad

theorem parameter_sum_error (d : ℕ) : ∃ E≥(1:ℝ),∀ (k : Type) [Field k] [Fintype k],
    d < ringChar k → ∀ (G : Poly (Alg k) 2), Irreducible G → G.totalDegree ≤ d →
    planePhaseFinite (affinePlaneZeros G) → ∀ ψ : AddChar k ℂ,
      ‖topTwistMaskedSum (affinePlaneZeros G) (X (Fin.last 1)) ψ -
        topTwistMaskedSum (locus G) (X (Fin.last 1)) ψ‖ ≤ E := by
  let b := 2+(d+1)+1
  let c := 2+((2*d+1)*d+1)+1
  obtain ⟨E,ep,count⟩ := finiteConstructible_card (b+c+b*c) 2
  refine ⟨E,ep,?_⟩
  intro k _ _ large G irr deg finite ψ
  let V := affinePlaneZeros G ∩ affinePlaneZeros (mask G)
  have cx : complexity V (b+c+b*c) := (affinePlaneZeros_complexity deg).inter
    (affinePlaneZeros_complexity ((mask_degree G).trans (Nat.mul_le_mul (by omega) deg)))
  have small : V.Finite := by
    by_cases pt : (affinePlaneZeros G).Nonempty
    · have sizes := projectionDegrees k G (deg.trans_lt large) finite pt
      have dg := iterated_degree G
      apply exceptional_finite G _ finite
      apply denominator_ne_zero ((MulEquiv.irreducible_iff (iterated (Alg k)).toMulEquiv).mpr irr)
      · exact dg.symm ▸ sizes.1
      · change (iterated (Alg k) G).natDegree < ringChar (Alg k)
        rw [dg, ← Algebra.ringChar_eq k (Alg k)]
        exact sizes.2
    exact Set.finite_empty.subset fun _ hx ↦ (pt ⟨_,hx.1⟩).elim
  rw [locus,topTwistMaskedSum_partition (affinePlaneZeros G) (affinePlaneZeros (mask G)),add_sub_cancel_right]
  exact (topTwistMaskedSum_le_finite V _ ψ small).trans (count _ V cx small).2

/-- The square-root estimate on the finite étale chart with its original
phase and character, with constants uniform in the plane equation. -/
def ParameterEstimate : Prop :=
  ∀ d : ℕ, ∃ (C : ℝ) (p₀ : ℕ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ P : Poly k 2, Irreducible (geometric P) → P.totalDegree ≤ d →
      planePhaseFinite (affinePlaneZeros (geometric P)) → planePhaseBound (locus (geometric P)) C

theorem ground_iff_parameter : TopTwistGroundPlaneEquation ↔ ParameterEstimate := by
  constructor <;> intro h d <;> obtain ⟨C,p,cp,bound⟩ := h d <;> obtain ⟨E,ep,err⟩ := parameter_sum_error d <;>
    refine ⟨C+E,max p d,by linarith,?_⟩ <;> intro k _ _ large P irr deg finite ψ nt <;>
    have dg : (geometric P).totalDegree≤d := by simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
  all_goals
    have cmp := err k ((le_max_right ..).trans_lt large) (geometric P) irr dg finite ψ
    have best := bound k ((le_max_left ..).trans_lt large) P irr deg finite ψ nt
    have absorb := mul_le_mul_of_nonneg_left (planePhase_sqrt_one k) (show 0≤E by linarith)
  · rw [norm_sub_rev] at cmp
    exact (norm_le_norm_add_norm_sub' ..).trans (by nlinarith [cmp,best])
  · exact (norm_le_norm_add_norm_sub' ..).trans (by nlinarith [cmp,best])

theorem topDegreeTwists_of_parameterEstimate (h : ParameterEstimate) : Claim.topDegreeTwists :=
  topDegreeTwists_of_groundPlaneEquation (ground_iff_parameter.mpr h)

end DimensionGrowth.PlanePhaseCover
