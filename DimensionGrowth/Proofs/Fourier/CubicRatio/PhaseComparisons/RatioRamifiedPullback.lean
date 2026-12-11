/-
The proof of `ratioEtale_genericField` is adapted from
`TauCeti/RingTheory/Etale/Connected.lean`.
Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Smooth.IntegralClosure
import TauCeti.RingTheory.Unramified.Field

/-! The simple branch point in the two quadratic ratio maps of the count with a plane in the base
and the six-variable regular-pencil count survives every connected finite étale base change. -/

public noncomputable section
open Polynomial
open scoped TensorProduct
namespace DimensionGrowth

variable (R K B : Type*) [CommRing R] [Field K] [Algebra R K] [IsIntegrallyClosedIn R K]
  [CommRing B] [Algebra R B] [Algebra.Etale R B] [ConnectedSpace (PrimeSpectrum B)]

/-- A connected étale algebra over a ring integrally closed in a field has field generic fibre.
This uses the semisimple generic fibre and smooth descent of integral elements from TauCeti. -/
theorem ratioEtale_genericField : IsField (K ⊗[R] B) := by
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B) :=
    Algebra.TensorProduct.includeRight_injective (isIntegrallyClosedIn_iff.mp ‹_›).1
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial (K ⊗[R] B) := hinj.nontrivial
  refine ⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩
  obtain ⟨e₀, he₀, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  have heint : IsIntegral R e₀ :=
    ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)),
      by simp [pow_two, he₀.eq]⟩
  obtain ⟨e, he⟩ := heint.exists_includeRight_eq
  have he' : IsIdempotentElem e :=
    isIdempotentElem_iff.mpr <| hinj <| by rw [map_mul, he, he₀.eq]
  rcases he'.eq_zero_or_eq_one_of_preconnectedSpace with rfl | rfl
  · exfalso
    apply hx
    have hxmem : x ∈ Ideal.span {e₀} := hspan ▸ Ideal.mem_span_singleton_self x
    simpa [← he] using hxmem
  · rw [map_one] at he
    exact isUnit_iff_exists_inv.mp
      (Ideal.span_singleton_eq_top.mp (hspan.symm ▸ he ▸ Ideal.span_singleton_one))

/-- A discriminant with a simple zero at a principal maximal ideal stays nonsquare
in the field of a connected finite étale cover. The result allows every characteristic. -/
theorem ratioEtale_simpleBranch [Module.Finite R B] {g h : R} (hg : g ≠ 0)
    (maximal : (Ideal.span {g}).IsMaximal) (simple : h ∉ Ideal.span {g})
    (y : K ⊗[R] B) : y ^ 2 ≠ algebraMap R (K ⊗[R] B) (g * h) := by
  intro hy
  let _ : Field (K ⊗[R] B) := (ratioEtale_genericField R K B).toField
  have hinjRK : Function.Injective (algebraMap R K) := (isIntegrallyClosedIn_iff.mp ‹_›).1
  have hinjB : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B) :=
    Algebra.TensorProduct.includeRight_injective hinjRK
  have : IsDomain B := hinjB.isDomain
    (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B).toRingHom
  have hinjRS : Function.Injective (algebraMap R B) := fun a b hab ↦ hinjRK <|
    (algebraMap K (K ⊗[R] B)).injective <| by
      simpa only [← IsScalarTower.algebraMap_apply R K (K ⊗[R] B), AlgHom.commutes] using
        congrArg (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B) hab
  have hyint : IsIntegral R y := ⟨X ^ 2 - C (g * h), monic_X_pow_sub_C _ (by decide),
    by simp [hy]⟩
  obtain ⟨z, hz⟩ := hyint.exists_includeRight_eq
  have heq : z ^ 2 = algebraMap R B g * algebraMap R B h := by
    apply hinjB
    simpa only [map_pow, hz, map_mul, AlgHom.commutes] using hy
  let P : Ideal R := Ideal.span {g}
  have : P.IsMaximal := maximal
  have hrad := Algebra.FormallyUnramified.isRadical_map_isMaximal R B P
  have principal : P.map (algebraMap R B) = Ideal.span {algebraMap R B g} := by
    simp [P, Ideal.map_span]
  rw [principal] at hrad
  have hzmem : z ∈ Ideal.span {algebraMap R B g} := hrad ⟨2, by
    rw [heq, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hzmem
  have hgB : algebraMap R B g ≠ 0 := fun e ↦ hg (hinjRS (e.trans (map_zero _).symm))
  have cancel : algebraMap R B h = algebraMap R B g * w ^ 2 := by
    apply mul_left_cancel₀ hgB
    rw [← heq, hw]
    ring
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinjRS]; exact bot_le)
  apply simple
  change h ∈ P
  rw [← hQ]
  change algebraMap R B h ∈ Q
  have hgQ : algebraMap R B g ∈ Q := by
    change g ∈ Q.under R
    rw [hQ]
    exact Ideal.mem_span_singleton_self _
  rw [cancel]
  exact Ideal.mul_mem_right _ _ hgQ

/-- The quadratic generic fibre of a simply branched double cover remains integral
over the generic field of every connected finite étale cover. -/
theorem ratioEtale_quadratic_irreducible [Module.Finite R B] {g h : R} (hg : g ≠ 0)
    (maximal : (Ideal.span {g}).IsMaximal) (simple : h ∉ Ideal.span {g}) :
    Irreducible (X ^ 2 - C (algebraMap R (K ⊗[R] B) (g * h)) : Polynomial (K ⊗[R] B)) := by
  let _ : Field (K ⊗[R] B) := (ratioEtale_genericField R K B).toField
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_two (ratioEtale_simpleBranch R K B hg maximal simple)

/-- If the ratio equation `ρ(1−ρ)=c` has no solution over the generic field of an
étale algebra, its full affine pullback is a domain. Monicity prevents vertical components. -/
theorem ratioEtale_pullbackDomain (c : R)
    (noRoot : ∀ y : K ⊗[R] B, y ^ 2 - y + algebraMap R (K ⊗[R] B) c ≠ 0) :
    IsDomain (AdjoinRoot (X ^ 2 - (X - C (algebraMap R B c)))) := by
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let _ : Field (K ⊗[R] B) := (ratioEtale_genericField R K B).toField
  let f : B[X] := X ^ 2 - (X - C (algebraMap R B c))
  let q : Polynomial (K ⊗[R] B) := X ^ 2 - (X - C (algebraMap R (K ⊗[R] B) c))
  have monic : f.Monic := monic_X_pow_sub (by rw [degree_X_sub_C]; norm_num)
  have deg : q.natDegree = 2 := by
    rw [show q = _ from rfl, natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have irr : Irreducible q := irreducible_of_degree_le_three_of_not_isRoot (by simp [deg]) <| by
    intro y root
    apply noRoot y
    simpa [q, IsRoot, sub_sub_eq_add_sub, sub_add_eq_add_sub] using root
  have : IsDomain (AdjoinRoot q) := AdjoinRoot.isDomain_of_prime irr.prime
  let e := AdjoinRoot.tensorAlgEquiv (R := R) (T := K) f q (by simp [f, q])
  have : IsDomain (K ⊗[R] AdjoinRoot f) := e.injective.isDomain e.toRingHom
  have : Module.Free B (AdjoinRoot f) := monic.free_adjoinRoot
  have : Module.Flat R (AdjoinRoot f) := Module.Flat.trans R B (AdjoinRoot f)
  have inj : Function.Injective (Algebra.TensorProduct.includeRight : AdjoinRoot f →ₐ[R] K ⊗[R] AdjoinRoot f) :=
    Algebra.TensorProduct.includeRight_injective (isIntegrallyClosedIn_iff.mp ‹_›).1
  exact inj.isDomain (Algebra.TensorProduct.includeRight : AdjoinRoot f →ₐ[R] K ⊗[R] AdjoinRoot f).toRingHom

end DimensionGrowth
