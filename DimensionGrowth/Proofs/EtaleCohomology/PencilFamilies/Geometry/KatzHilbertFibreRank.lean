/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import all StacksFrontier.RingTheory.Fitting.Rank
import StacksFrontier.RingTheory.Module.Projective.LocallyConstantRank
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.Jacobson.Polynomial
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The constant-rank step of the Hilbert polynomial flatness criterion on the
reduced parameter line in Katz, Lemma 9 (Hartshorne III, Theorem 9.9). -/
public section
open PrimeSpectrum Polynomial
namespace DimensionGrowth.Katz

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Upper semicontinuity of fibre dimension for a finite module, from Stacks 07ZC. -/
theorem isOpen_fibreFinrank_le (n : ℕ) :
    IsOpen {p : PrimeSpectrum R | Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) ≤ n} := by
  have h : {p : PrimeSpectrum R | Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) ≤ n} =
      (zeroLocus (fittingIdeal (R := R) (M := M) (n : ℤ) : Set R))ᶜ := by
    ext p
    exact ((fittingIdeal_local_generation_tfae (M := M) n p.asIdeal).out 1 2).symm
  rw [h]
  exact (isClosed_zeroLocus _).isOpen_compl

/-- For a finite module on a Jacobson base, constant fibre dimension at the
closed points forces that same dimension at every point, including the generic points. -/
theorem fibreFinrank_eq_of_maximal [IsJacobsonRing R] (r : ℕ)
    (closed : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) = r) (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) = r := by
  let rank (x : PrimeSpectrum R) := Module.finrank x.asIdeal.ResidueField (x.asIdeal.Fiber M)
  have op (n : ℕ) : IsOpen {x | rank x ≤ n} := isOpen_fibreFinrank_le M n
  change rank p = r
  apply le_antisymm
  · by_contra h
    obtain ⟨q, hq, hclosed⟩ := nonempty_inter_closedPoints
      (show ({x | rank x ≤ r}ᶜ : Set (PrimeSpectrum R)).Nonempty from ⟨p, h⟩)
      (op r).isClosed_compl.isLocallyClosed
    exact hq (closed q ((isClosed_singleton_iff_isMaximal q).mp hclosed)).le
  · by_contra! h
    obtain ⟨q, hq, hclosed⟩ := nonempty_inter_closedPoints
      (show ({x | rank x ≤ rank p} : Set (PrimeSpectrum R)).Nonempty from ⟨p, le_refl (rank p)⟩)
      (op (rank p)).isLocallyClosed
    exact h.not_ge ((closed q ((isClosed_singleton_iff_isMaximal q).mp hclosed)).ge.trans hq)

/-- A finite module of constant closed-fibre dimension is flat on a reduced
Jacobson base. Reducedness is the essential hypothesis in this implication. -/
theorem flat_of_closedFibreFinrank [IsJacobsonRing R] [IsReduced R] (r : ℕ)
    (closed : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) = r) : Module.Flat R M := by
  have same : (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M)) =
      Function.const (PrimeSpectrum R) r := funext (fibreFinrank_eq_of_maximal M r closed)
  have hp : Module.Projective R M := (Module.projective_iff_isLocallyConstant_finrank_fiber R M).2
    (same.symm ▸ IsLocallyConstant.const r)
  infer_instance

/-- The maximal ideals of the geometric parameter line are precisely the kernels at scalars. -/
theorem maximalIdeal_eq_ker_eval {k : Type*} [Field k] [IsAlgClosed k]
    (I : Ideal (Polynomial k)) (hI : I.IsMaximal) :
    ∃ t : k, I = RingHom.ker (evalRingHom t) := by
  let g := Submodule.IsPrincipal.generator I
  have hg : Ideal.span ({g} : Set (Polynomial k)) = I := I.span_singleton_generator
  have hdeg : g.degree ≠ 0 := fun h ↦ hI.ne_top
    (hg.symm.trans (Ideal.span_singleton_eq_top.mpr (isUnit_iff_degree_eq_zero.mpr h)))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hdeg
  refine ⟨t, hI.eq_of_le (RingHom.ker_ne_top _) ?_⟩
  rw [← hg, Ideal.span_le, Set.singleton_subset_iff]
  exact ht

/-- At the parameter t the residue-field fibre dimension is the k-dimension
of the graded piece modulo (T−t). -/
theorem finrank_fibre_eq_quotient_at {k : Type*} [Field k] (M : Type*)
    [AddCommGroup M] [Module k M] [Module (Polynomial k) M] [IsScalarTower k (Polynomial k) M]
    (t : k) (I : Ideal (Polynomial k)) [I.IsMaximal] (hI : I = RingHom.ker (evalRingHom t)) :
    Module.finrank I.ResidueField (I.Fiber M) =
      Module.finrank k (M ⧸ I • (⊤ : Submodule (Polynomial k) M)) := by
  have bij : Function.Bijective (algebraMap k I.ResidueField) := by
    refine ⟨(algebraMap k I.ResidueField).injective, ?_⟩
    intro y
    obtain ⟨g, rfl⟩ := I.algebraMap_residueField_surjective y
    use g.eval t
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) I.ResidueField, ← sub_eq_zero, ← map_sub]
    apply Ideal.algebraMap_residueField_eq_zero.mpr
    rw [hI]
    change (C (g.eval t) - g).eval t = 0
    simp
  let e : I.Fiber M ≃ₗ[Polynomial k] M ⧸ I • (⊤ : Submodule (Polynomial k) M) :=
    (TensorProduct.congr (LinearEquiv.ofBijective
      ((Algebra.linearMap ((Polynomial k) ⧸ I) I.ResidueField).restrictScalars (Polynomial k))
      I.bijective_algebraMap_quotient_residueField).symm (LinearEquiv.refl _ M)).trans
      (TensorProduct.quotTensorEquivQuotSMul M I)
  have h := Module.finrank_mul_finrank k I.ResidueField (I.Fiber M)
  rw [Module.finrank_of_bijective_algebraMap bij, one_mul] at h
  exact h.trans (e.restrictScalars k).finrank_eq

/-- Constancy at the scalar parameters of the geometric affine line suffices
for flatness of a finite module. This uses the actual evaluated quotients. -/
theorem flat_of_evaluated_quotients {k : Type*} [Field k] [IsAlgClosed k] (M : Type*)
    [AddCommGroup M] [Module k M] [Module (Polynomial k) M] [IsScalarTower k (Polynomial k) M]
    [Module.Finite (Polynomial k) M] (r : ℕ)
    (closed : ∀ t : k, Module.finrank k
      (M ⧸ Ideal.span {X - C t} • (⊤ : Submodule (Polynomial k) M)) = r) : Module.Flat (Polynomial k) M := by
  apply flat_of_closedFibreFinrank M r
  intro p hp
  have := hp
  obtain ⟨t, ht⟩ := maximalIdeal_eq_ker_eval p.asIdeal hp
  rw [finrank_fibre_eq_quotient_at M t p.asIdeal ht, ht, Polynomial.ker_evalRingHom]
  exact closed t

section
variable [IsDomain R]

/-- Over a domain, a finite module is free at any prime where its fibre has generic dimension. -/
theorem free_atPrime_of_finrank_eq_generic (p : Ideal R) [p.IsPrime]
    (same : Module.finrank p.ResidueField (p.Fiber M) = Module.finrank (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber M)) :
    Module.Free (Localization.AtPrime p) (LocalizedModule.AtPrime p M) := by
  let r := Module.finrank (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber M)
  obtain ⟨g, hg⟩ := ((fittingIdeal_local_generation_tfae (M := M) r p).out 2 3).mp same.le
  have prev : fittingIdeal (R := R) (M := M) ((r : ℤ) - 1) = ⊥ := by
    cases hr : r with
    | zero => exact fittingIdeal_eq_bot_of_lt_zero (by norm_num)
    | succ n =>
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega]
      apply le_bot_iff.mp
      by_contra hp
      have := ((fittingIdeal_local_generation_tfae (M := M) n (⊥ : Ideal R)).out 1 2).mp hp
      change r ≤ n at this
      omega
  exact Module.Free.of_basis (basis_of_span_eq_top_of_fittingIdeal_eq_bot r g hg
    (by rw [fittingIdeal_localizedModule_eq_map, prev, Ideal.map_bot])).some

/-- An irreducible scalar acts injectively if the fibre has generic rank at its zero. -/
theorem eq_zero_of_irreducible_smul_of_finrank_eq_generic [IsPrincipalIdealRing R]
    {a : R} (ha : Irreducible a) (p : Ideal R) [p.IsPrime] (hp : p = Ideal.span {a})
    (same : Module.finrank p.ResidueField (p.Fiber M) = Module.finrank (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber M))
    {x : M} (hx : a • x = 0) : x = 0 := by
  have := free_atPrime_of_finrank_eq_generic M p same
  let f := LocalizedModule.mkLinearMap p.primeCompl M
  have hnon : algebraMap R (Localization.AtPrime p) a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)).mpr ha.ne_zero
  have hz : algebraMap R (Localization.AtPrime p) a • f x = 0 := by
    rw [algebraMap_smul, ← f.map_smul, hx, map_zero]
  have he : f x = f 0 := (smul_eq_zero.mp hz).resolve_left hnon |>.trans f.map_zero.symm
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl f).mp he
  have hnot : ¬ a ∣ (s : R) := fun h ↦ s.property (le_of_eq hp.symm (Ideal.mem_span_singleton.mpr h))
  obtain ⟨u,v,huv⟩ := (ha.isCoprime_or_dvd (s : R)).resolve_right hnot
  have hs' : (s : R) • x = 0 := by simpa [Submonoid.smul_def] using hs
  calc
    x = (u * a + v * (s : R)) • x := by rw [huv, one_smul]
    _ = 0 := by simp [add_smul, mul_smul, hx, hs']

end

end DimensionGrowth.Katz
