/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The original free plane of a five- or six-output ternary endpoint
descends in odd characteristic. The annihilator of polar differences in
a nonzero direction injects into the three-dimensional binary quadrics. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {f n : ℕ}

/-- If output differences along a nonzero input direction are contained
in J, linear combinations annihilating J are read off a transverse
plane. There are only three independent homogeneous quadrics on it. -/
theorem ternaryOutputs_translationRank [Infinite k] (M : NormalForms k 3 f)
    (p : Vec k 3) (np : p ≠ 0) (J : Submodule k (Vec k f))
    (variation : ∀ c : k, ∀ x, M.mapValue (x+c • p) - M.mapValue x ∈ J) :
    f ≤ finrank k J + 3 := by
  classical
  obtain ⟨j, nj⟩ := Function.ne_iff.mp np
  change p j ≠ 0 at nj
  let L : Vec k 2 →ₗ[k] Vec k 3 :=
    LinearMap.pi (j.insertNth 0 (fun i : Fin 2 ↦ LinearMap.proj i))
  have split (x : Vec k 3) : ∃ (u : Vec k 2) (c : k), L u + c • p = x := by
    let c := x j/p j
    let u := j.removeNth (x-c • p)
    refine ⟨u, c, funext fun i ↦ ?_⟩
    induction i using j.succAboveCases with
    | x => simp [L, c, div_mul_cancel₀ _ nj]
    | p t => simp [L, u, Fin.removeNth]
  let D := J.dualAnnihilator
  let e := dotProductEquiv k (Fin f)
  let comb := (ternaryCombination M).comp (e.symm.toLinearMap.comp D.subtype)
  let restr := (linearPullback L).toLinearMap.comp ((PlaneQuadrics k).subtype.comp comb)
  let B := homogeneousSubmodule (Fin 2) k 2
  let R := restr.codRestrict B fun a ↦ homogeneous_linearPullback L (comb a).property
  have value (a : D) (x : Vec k 3) : eval x (comb a).val = a.val (M.mapValue x) := by
    have evalComb : eval x (comb a).val = (e.symm a.val) ⬝ᵥ M.mapValue x := by
      simp [comb, ternaryCombination, Fintype.linearCombination_apply, smul_eq_C_mul,
        NormalForms.mapValue, dotProduct]
    exact evalComb.trans (congrArg (fun l : Module.Dual k (Vec k f) ↦ l (M.mapValue x)) (e.apply_symm_apply a.val))
  have inj : Function.Injective R := by
    intro a b eq
    have restriction : linearPullback L (comb a).val = linearPullback L (comb b).val := congrArg Subtype.val eq
    have onPlane (u : Vec k 2) : a.val (M.mapValue (L u)) = b.val (M.mapValue (L u)) := by
      rw [← value a, ←value b, ←eval_linearPullback, restriction, eval_linearPullback]
    have unchanged (d : D) (u : Vec k 2) (c : k) :
        d.val (M.mapValue (L u+c • p)) = d.val (M.mapValue (L u)) := by
      have annihilates := (Submodule.mem_dualAnnihilator (W := J) d.val).mp d.property _ (variation c (L u))
      simpa only [map_sub, sub_eq_zero] using annihilates
    have everywhere : (comb a).val = (comb b).val := by
      apply MvPolynomial.funext
      intro x
      obtain ⟨u, c, rfl⟩ := split x
      rw [value, value, unchanged a, unchanged b, onPlane]
    have coeff : e.symm a.val = e.symm b.val :=
      (ternaryCombination_injective M) (Subtype.ext everywhere)
    exact Subtype.ext (e.symm.injective coeff)
  have bound := LinearMap.finrank_le_finrank_of_injective (f := R) inj
  have three : finrank k B = 3 := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    decide
  change finrank k D ≤ finrank k B at bound
  rw [three] at bound
  have total := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  rw [finrank_fin_fun] at total
  change finrank k J + finrank k D = f at total
  omega

/-- Every conjugate of the chosen free plane is the same plane. This
uses only odd characteristic, independence and the number of outputs. -/
theorem fiveTernary_freePlane_stable (E : Endpoint k n f 3) (large : 5 ≤ f)
    (two : (2 : Alg k) ≠ 0) (indep : LinearIndependent (Alg k) E.H)
    (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
  let M := endpointNormalForms E indep
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction n σ U
  have base := (fiveTernary_base_subsingleton M large).finite
  obtain ⟨J, small, variation⟩ := endpointConjugate_outputRank E two indep base σ
  have incl : V ≤ U := by
    intro z hz
    change endpointNormalProjection E z = 0
    by_contra nz
    have pv : endpointNormalProjection E z ∈ V.map (endpointNormalProjection E) := ⟨z, hz, rfl⟩
    have lower := ternaryOutputs_translationRank M _ nz J (fun c x ↦
      variation _ ((V.map (endpointNormalProjection E)).smul_mem c pv) x)
    omega
  exact Submodule.eq_of_le_of_finrank_eq incl (geometricPlaneAction_finrank σ U)

/-- Descent is proved for the whole free plane over the given ground
field. Its initially chosen geometric basis is arbitrary. -/
theorem fiveTernary_freePlane_descends [IsGalois k (Alg k)] (E : Endpoint k n f 3) (large : 5 ≤ f)
    (two : (2 : Alg k) ≠ 0) (indep : LinearIndependent (Alg k) E.H) :
    finrank k (maximalRationalEndpointSpace E) = f := by
  let U := geometricEndpointFreePlane E
  have desc := baseSpace_of_galoisStable U (fun σ ↦ by
    rw [←endpointAction_image]
    exact congrArg SetLike.coe (fiveTernary_freePlane_stable E large two indep σ))
  have rank := congrArg (fun A : Submodule (Alg k) (Vec (Alg k) n) ↦ finrank (Alg k) A) desc
  rw [baseSpace_finrank] at rank
  exact rank.trans (endpointFramePlane_finrank E.frame)

/-- At every odd residue field, the original one-scalar transform is
O(q^5) for five ternary outputs and O(q^6) for six. Its support has
codimension at least two and three, respectively. -/
theorem fiveTernary_singleTransform (f b : ℕ) (large : 5 ≤ f) :
    ∃ (C : ℝ) (B : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+3) f 3)
      (indep : LinearIndependent (Alg k) E.H) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → ψ ≠ 1 → complexity E.openSet b →
      (∀ x ∈ E.normalOpen, (endpointNormalForms E indep).mapValue x ≠ 0) →
      ∃ S : Set (Vec (Alg k) (f+3)), complexity S B ∧ codimAtLeast S (f-3) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^f ∧
          (¬geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C, B, bound⟩ := fiveTernary_singleTransform_of_rationalPlane f b large
  refine ⟨C, B, ?_⟩
  intro k _ _ E indep ψ odd nontriv bounded avoid
  have two : (2 : Alg k) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  exact bound k E indep ψ (fiveTernary_freePlane_descends E large two indep) nontriv bounded avoid

end DimensionGrowth
