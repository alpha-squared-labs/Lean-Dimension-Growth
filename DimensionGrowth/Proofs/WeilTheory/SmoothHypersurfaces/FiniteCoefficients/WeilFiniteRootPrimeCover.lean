/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootImagePullback

/-! The Jacobian opens cover every prime of the finite-root spatial face
over the discriminant open of the universal coefficient scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k]

theorem coefficients_of_universalSpecialization {K : Type} [Field K] (m d : ℕ)
    (φ : CoeffRing k m d →+* K) :
    letI := (φ.comp C).toAlgebra
    (coefficients k m d (map φ (universalPhase k m d))).toRingHom = φ := by
  let := (φ.comp C).toAlgebra
  apply MvPolynomial.ringHom_ext
  · intro c; simp only [coefficients,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_C]; rfl
  · intro l; simp [coefficients,universalPhase,coeff_map,coeff_affineFromCoefficients]

variable (m d : ℕ)
local notation "R₀" => CoeffRing k (m+1) (d+1)
local notation "S₀" => Poly (R₀) (m+2)
local notation "F₀" => universalPhase k (m+1) (d+1)
local notation "s₀" => Fin.succ (0:Fin (m+1))

/-- The tangent minors in directions distinct from the spatial boundary
coordinate cover the full closed face, including its nonclosed points. -/
theorem finiteRootJacobianPrimeCover (a : Fin (m+1)) (q : ℕ) (p : PrimeSpectrum (S₀))
    (good : Spec.algebraMap (R₀) (S₀) p ∈ parameterOpen k m d)
    (face : (X (s₀) : S₀) ∈ p.asIdeal)
    (on : finiteRootEquation a (F₀) (d+1) q ∈ p.asIdeal) :
    ∃ j : Fin m, pderiv j.succ.succ (finiteRootEquation a (F₀) (d+1) q) ∉ p.asIdeal := by
  let κ := p.asIdeal.ResidueField
  let K := AlgebraicClosure κ
  let ρ := (algebraMap κ K).comp (algebraMap (S₀) κ)
  let φ := ρ.comp (C : R₀ →+* S₀)
  let x : Fin (m+2) → K := fun i ↦ ρ (X i)
  let F := map φ (F₀)
  let G := finiteRootEquation a (F₀) (d+1) q
  let := (φ.comp C).toAlgebra
  have ker (f : S₀) : ρ f = 0 ↔ f ∈ p.asIdeal := by
    change algebraMap κ K (algebraMap (S₀) κ f) = 0 ↔ _
    rw [map_eq_zero,Ideal.algebraMap_residueField_eq_zero]
  have ev : eval₂Hom φ x = ρ := by apply MvPolynomial.ringHom_ext <;> simp [φ,x]
  have spec : Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint K) = p := by
    apply PrimeSpectrum.ext
    ext f
    change ρ f ∈ (IsLocalRing.closedPoint K).asIdeal ↔ _
    rw [(IsLocalRing.closedPoint K).asIdeal.eq_bot_of_prime,Ideal.mem_bot,ker]
  have coeff := coefficients_of_universalSpecialization k (m+1) (d+1) φ
  have goodF : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom) (IsLocalRing.closedPoint K) ∈ parameterOpen k m d := by
    rw [coeff]
    change Spec.algebraMap (R₀) (S₀) (Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint K)) ∈ _
    rwa [spec]
  have xs : x = Fin.cons (x 0) (Fin.cons 0 (fun i : Fin m ↦ x i.succ.succ)) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => cases i using Fin.cases with
                | zero => exact (ker _).mpr face
                | succ i => simp
  have evaluated (P : S₀) : eval x (map φ P) = ρ P := by
    rw [MvPolynomial.eval_map]
    exact DFunLike.congr_fun ev P
  have Gmap : map φ G = finiteRootEquation a F (d+1) q := finiteRootEquation_map ..
  have onF : eval (Fin.cons (x 0) (Fin.cons 0 (fun i : Fin m ↦ x i.succ.succ))) (finiteRootEquation a F (d+1) q) = 0 := by
    rw [←xs,←Gmap,evaluated]
    exact (ker _).mpr on
  have deg : F.totalDegree ≤ d+1 := by
    change (map φ (affineFromCoefficients _)).totalDegree ≤ _
    rw [map_affineFromCoefficients]
    exact degree_affineFromCoefficients _
  obtain ⟨j,hj⟩ := finiteRootEquation_transverse k a F d q deg goodF _ _ onF
  rw [←xs,←Gmap,pderiv_map,evaluated] at hj
  exact ⟨j,fun mem ↦ hj ((ker _).mpr mem)⟩

end DimensionGrowth.WeilDeformation
