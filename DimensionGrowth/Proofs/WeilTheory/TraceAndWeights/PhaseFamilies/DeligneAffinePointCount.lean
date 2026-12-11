/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The rational point estimate in Weil II, §1.4.6, used in Lemma 1.8.1.
The number of points of an affine d-dimensional scheme over each finite
extension is at most a fixed constant times the d-th power of its cardinality. -/

@[expose] public noncomputable section
open scoped TensorProduct
open Module MvPolynomial
namespace DimensionGrowth.Deligne

/-- A single generating family for a finite algebra bounds the number
of points in every field-valued fibre, including nonreduced fibres. -/
theorem finiteAlgebra_fibre_card {P A : Type} [CommRing P] [CommRing A] [Algebra P A]
    [Module.Finite P A] {n : ℕ} (x : Fin n → A) (hx : Submodule.span P (Set.range x) = ⊤)
    (E : Type) [Field E] [Algebra P E] : Finite (A →ₐ[P] E) ∧ Nat.card (A →ₐ[P] E) ≤ n := by
  let B := E ⊗[P] A
  let lift (g : A →ₐ[P] E) : B →ₐ[E] E :=
    Algebra.TensorProduct.lift (AlgHom.id E E) g (fun _ _ ↦ Commute.all _ _)
  have inj : Function.Injective lift := by
    intro g h eq
    ext a
    have heq := DFunLike.congr_fun eq (1 ⊗ₜ[P] a)
    change 1 * g a = 1 * h a at heq
    simpa using heq
  have : Finite (A →ₐ[P] E) := Finite.of_injective _ inj
  refine ⟨inferInstance, (Nat.card_le_card_of_injective _ inj).trans ((card_algHom_le_finrank E B E).trans ?_)⟩
  let v (i : Fin n) : B := 1 ⊗ₜ[P] x i
  have span : Submodule.span E (Set.range v) = ⊤ := by
    have h := congrArg (Submodule.baseChange E) hx
    change Submodule.span E (Set.range (((TensorProduct.mk P E A) 1) ∘ x)) = ⊤
    rw [Set.range_comp]
    simpa only [Submodule.baseChange_top, Submodule.baseChange_span] using h
  exact (finrank_le_of_span_eq_top span).trans_eq (Fintype.card_fin n)

/-- For a finite projection to affine d-space over k, the implied constant
is chosen before the extension field. -/
theorem finiteProjection_pointCount {K A : Type} [Field K] [CommRing A] [Algebra K A] (d : ℕ)
    (a : MvPolynomial (Fin d) K →ₐ[K] A) (finite : a.Finite) :
    ∃ C : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra K E],
      Finite (A →ₐ[K] E) ∧ Nat.card (A →ₐ[K] E) ≤ C * Fintype.card E ^ d := by
  classical
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := a.toRingHom.toAlgebra
  have : Module.Finite P A := finite
  obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R := P) (M := A)
  refine ⟨n, fun E _ _ _ ↦ ?_⟩
  let v (g : A →ₐ[K] E) (i : Fin d) := g (a (MvPolynomial.X i))
  let fib (t : Fin d → E) := {g : A →ₐ[K] E // v g = t}
  have bound (t : Fin d → E) : Nonempty (fib t ↪ Fin n) := by
    let e := MvPolynomial.aeval (R := K) t
    let : Algebra P E := e.toRingHom.toAlgebra
    let l (g : fib t) : A →ₐ[P] E :=
      { toRingHom := g.val.toRingHom
        commutes' := fun b ↦ by
          have eq : g.val.comp a = e := (MvPolynomial.aeval_unique (g.val.comp a)).trans
            (congrArg (MvPolynomial.aeval (R := K)) g.property)
          exact DFunLike.congr_fun eq b }
    have inj : Function.Injective l := fun _ _ h ↦ Subtype.ext (AlgHom.ext (fun z ↦ DFunLike.congr_fun h z))
    obtain ⟨fin,card⟩ := finiteAlgebra_fibre_card x hx E
    let := Fintype.ofFinite (A →ₐ[P] E)
    have card' : Fintype.card (A →ₐ[P] E) ≤ n := by simpa using card
    exact ⟨((⟨l, inj⟩ : fib t ↪ (A →ₐ[P] E)).trans (Fintype.equivFin _).toEmbedding).trans
      (Fin.castLEEmb card')⟩
  let combine : (Σ t, fib t) ↪ Σ _t : Fin d → E, Fin n :=
    Function.Embedding.sigmaMap (.refl _) (fun t ↦ (bound t).some)
  let emb := ((Equiv.sigmaFiberEquiv v).symm.toEmbedding.trans combine).trans
    (Equiv.sigmaEquivProd (Fin d → E) (Fin n)).toEmbedding
  refine ⟨Finite.of_injective _ emb.injective, ?_⟩
  simpa [Nat.card_prod, Nat.card_fun, Nat.mul_comm] using Nat.card_le_card_of_injective emb emb.injective

/-- The fixed-affine-scheme point-count estimate over every finite extension.
For affine curves, d = 1 gives the growth rate used in Weil II (1.8.1.1). -/
theorem affine_pointCount_of_dimension {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (d : ℕ) (dim : ringKrullDim A ≤ d) :
    ∃ C : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra K E],
      Finite (A →ₐ[K] E) ∧ Nat.card (A →ₐ[K] E) ≤ C * Fintype.card E ^ d := by
  classical
  cases subsingleton_or_nontrivial A with
  | inl h =>
    refine ⟨0, fun E _ _ _ ↦ ?_⟩
    have : IsEmpty (A →ₐ[K] E) := ⟨fun g ↦ zero_ne_one ((map_zero g).symm.trans
      ((congrArg g (Subsingleton.elim 0 1)).trans (map_one g)))⟩
    exact ⟨inferInstance, by simp⟩
  | inr h =>
    obtain ⟨e,a,inj,finite⟩ := exists_finite_inj_algHom_of_fg K A
    have le : e ≤ d := by
      algebraize [a.toRingHom]
      have : FaithfulSMul (MvPolynomial (Fin e) K) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
      have : Module.Finite (MvPolynomial (Fin e) K) A := finite
      have eq : ringKrullDim A = e := by
        simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
          using dimension_eq_of_integral_extension (R := MvPolynomial (Fin e) K) (A := A)
      rw [eq] at dim
      exact_mod_cast dim
    obtain ⟨C, bound⟩ := finiteProjection_pointCount e a finite
    refine ⟨C, fun E _ _ _ ↦ ⟨(bound E).1, (bound E).2.trans ?_⟩⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos le)

open CategoryTheory AlgebraicGeometry

/-- Field-valued points of a subscheme of an affine k-scheme. -/
abbrev affineSubschemePoints {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {U : Scheme.{0}} (j : U ⟶ Spec (.of A)) (L : Type) [Field L] [Algebra K L] :=
  {s : Spec (.of L) ⟶ U // (s ≫ j) ≫ Spec.algebraMap K A = Spec.algebraMap K L}

/-- A monomorphism into an affine curve gives the same uniform point-count
bound for its scheme-valued points. In particular this applies to every open. -/
theorem affineCurve_subschemePointCount {K A : Type} [Field K] [Fintype K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (dim : ringKrullDim A ≤ 1) {U : Scheme.{0}}
    (j : U ⟶ Spec (.of A)) [Mono j] :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Fintype L] [Algebra K L],
      Finite (affineSubschemePoints (K := K) j L) ∧
      Nat.card (affineSubschemePoints (K := K) j L) ≤ C * Fintype.card K ^ Module.finrank K L := by
  obtain ⟨C,bound⟩ := affine_pointCount_of_dimension (K := K) (A := A) 1 (by simpa using dim)
  refine ⟨C, fun L _ _ _ ↦ ?_⟩
  let e : affineSubschemePoints (K := K) j L ↪ (A →ₐ[K] L) :=
    { toFun := fun s ↦ Spec.homEquivAlgHom ⟨s.val ≫ j, s.property⟩
      inj' := fun s t h ↦ Subtype.ext ((cancel_mono j).mp
        (congrArg Subtype.val (Spec.homEquivAlgHom.injective h))) }
  obtain ⟨finite,card⟩ := bound L
  rw [← Module.card_eq_pow_finrank (K := K) (V := L)]
  exact ⟨Finite.of_injective e e.injective, (Nat.card_le_card_of_injective e e.injective).trans (by simpa using card)⟩

end DimensionGrowth.Deligne
