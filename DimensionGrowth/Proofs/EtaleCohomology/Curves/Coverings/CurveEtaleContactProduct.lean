/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.LinearAlgebra.PiTensorProduct.Option
public import TauCeti.RingTheory.PiTensorProduct.Map
public import Mathlib.Data.Fintype.Option
public import TauCeti.RingTheory.Derivation.FormallyEtale

/-! Independent base changes of an étale parameter chart for moving
contact points. Over the ring of the simple point, section coefficients,
and all moving parameter values, the marked ambient algebra is étale. -/

@[expose] public noncomputable section
open TensorProduct MvPolynomial
namespace DimensionGrowth.CurveInterpolation

section FiniteTensor
open PiTensorProduct
universe u v w
variable {R : Type u} [CommRing R]

/- The finite-product induction uses the reindex, empty, and option
equivalences from TauCeti.RingTheory.PiTensorProduct.Equiv. -/
private def contactReindex {ι κ : Type*} (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (e : ι ≃ κ) :
    (⨂[R] i, A i) ≃ₐ[R] ⨂[R] j, A (e.symm j) :=
  AlgEquiv.ofLinearEquiv (reindex R A e) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, reindex_tprod, Pi.mul_def]

private def contactEmpty (ι : Type*) [IsEmpty ι] (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] : (⨂[R] i, A i) ≃ₐ[R] R :=
  AlgEquiv.ofLinearEquiv (isEmptyEquiv ι) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, isEmptyEquiv_apply_tprod]
private def contactOption {ι : Type*} (A : Option ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (⨂[R] i, A i) ≃ₐ[R] (⨂[R] i, A (some i)) ⊗[R] A none :=
  AlgEquiv.ofLinearEquiv (optionEquiv A) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, optionEquiv_tprod, Algebra.TensorProduct.tmul_mul_tmul, Pi.mul_def]

private theorem finiteTensorEtale {ι : Type v} [Finite ι] (A : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Algebra.Etale R (A i)] :
    Algebra.Etale R (⨂[R] i, A i) := by
  suffices h : ∀ (ι : Type v) [Finite ι] (A : ι → Type w) [∀ i, CommRing (A i)]
      [∀ i, Algebra R (A i)] [∀ i, Algebra.Etale R (A i)],
      Algebra.Etale R (⨂[R] i, A i) from h ι A
  intro ι _
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro A _ _ _
    have := ih (fun i ↦ A (e i))
    exact .of_equiv (contactReindex A e.symm).symm
  | h_empty =>
    intro A _ _ _
    exact .of_equiv (contactEmpty _ A).symm
  | h_option ih =>
    intro A _ _ _
    have := ih (fun i ↦ A (some i))
    have : Algebra.Etale R ((⨂[R] i, A (some i)) ⊗[R] A none) :=
      .comp R (⨂[R] i, A (some i)) _
    exact .of_equiv (contactOption A).symm

end FiniteTensor

variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A] [Algebra (Polynomial k) A]
  [IsScalarTower k (Polynomial k) A]

/-- The simple point runs on `Spec A`. The polynomial variables give the
section coefficients and one independent parameter for each moving point. -/
abbrev contactParameterRing (A ι : Type) [CommRing A] := MvPolynomial (Option ι ⊕ ι) A

local notation "B" => contactParameterRing A ι

/-- Send the polynomial coordinate of a single copy of the curve chart to
its own position variable in the base. -/
def contactPositionBase (i : ι) : Polynomial k →+* B :=
  (Polynomial.aeval (R := k) (X (Sum.inr i) : B)).toRingHom

section BaseChange
variable {P S C : Type} [CommRing P] [CommRing S] [CommRing C] [Algebra P C]

/-- Base change of an affine algebra along an explicitly chosen ring map. -/
def contactPullback (f : P →+* S) (C : Type) [CommRing C] [Algebra P C] : Type :=
  letI := f.toAlgebra
  S ⊗[P] C

instance (f : P →+* S) : CommRing (contactPullback f C) := by unfold contactPullback; infer_instance
instance (f : P →+* S) : Algebra S (contactPullback f C) := by unfold contactPullback; infer_instance
instance (f : P →+* S) [Algebra.Etale P C] : Algebra.Etale S (contactPullback f C) := by
  unfold contactPullback; infer_instance

def pullbackPosition (f : P →+* S) : C →+* contactPullback f C := by
  letI := f.toAlgebra
  exact (Algebra.TensorProduct.includeRight : C →ₐ[P] S ⊗[P] C).toRingHom

private lemma pullbackPosition_parameter (f : P →+* S) (p : P) :
    pullbackPosition (C := C) f (algebraMap P C p) = algebraMap S (contactPullback f C) (f p) := by
  let := f.toAlgebra
  have e : Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap P S) =
      (Algebra.TensorProduct.includeRight : C →ₐ[P] S ⊗[P] C).toRingHom.comp (algebraMap P C) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  exact (RingHom.congr_fun e p).symm

/-- A compatible point on the chart and its parameter base extends to a
point of their fibre product. The extension recovers the given chart point. -/
theorem contactPullback_point {K : Type} [CommRing K] [Algebra S K] (f : P →+* S)
    (y : C →+* K) (compat : ∀ p, y (algebraMap P C p) = algebraMap S K (f p)) :
    ∃ z : contactPullback f C →ₐ[S] K, ∀ a, z (pullbackPosition f a) = y a := by
  let := f.toAlgebra
  let : Algebra P K := ((algebraMap S K).comp f).toAlgebra
  have : IsScalarTower P S K := .of_algebraMap_eq' rfl
  let y' : C →ₐ[P] K := { y with commutes' := compat }
  let z := Algebra.TensorProduct.lift (Algebra.ofId S K) y' (fun _ _ ↦ Commute.all _ _)
  refine ⟨z,fun a ↦ ?_⟩
  change (algebraMap S K 1) * y a = y a
  simp

end BaseChange

/-- Each moving factor uses its own polynomial position coordinate. -/
abbrev contactPositionFactor (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra (Polynomial k) A] {ι : Type} (i : ι) : Type :=
  contactPullback (contactPositionBase (k := k) (A := A) i) A

/-- The ambient algebra of independent marked chart points. -/
abbrev etaleContactProduct (k A ι : Type) [Field k] [CommRing A] [Algebra k A] [Algebra (Polynomial k) A] :=
  ⨂[contactParameterRing A ι] (i : ι), contactPositionFactor k A i

omit [IsScalarTower k (Polynomial k) A] in
/-- The product of the independent chart factors stays étale over the
joint coordinate and section-coefficient space. -/
theorem etaleContactProduct_etale [Finite ι] [Algebra.Etale (Polynomial k) A] :
    Algebra.Etale B (etaleContactProduct k A ι) := finiteTensorEtale _

/-- A function on the curve chart can be evaluated at each actual moving
point, as a function on the ambient product. -/
def etaleContactPosition [DecidableEq ι] (i : ι) : A →+* etaleContactProduct k A ι :=
  (PiTensorProduct.singleAlgHom (R := B) (A := contactPositionFactor k A) i).toRingHom.comp
    (pullbackPosition (contactPositionBase (k := k) (A := A) i))

omit [IsScalarTower k (Polynomial k) A] in
/-- Each marked curve point lies over the corresponding independent
position variable. -/
theorem etaleContactPosition_parameter [DecidableEq ι] (i : ι) (p : Polynomial k) :
    etaleContactPosition i (algebraMap (Polynomial k) A p) =
      algebraMap B (etaleContactProduct k A ι) (contactPositionBase (A := A) i p) := by
  let v := PiTensorProduct.singleAlgHom (R := B) (A := contactPositionFactor k A) i
  exact (congrArg v (pullbackPosition_parameter (C := A) (contactPositionBase (A := A) i) p)).trans
    (v.commutes (contactPositionBase (A := A) i p))

omit [IsScalarTower k (Polynomial k) A] in
/-- Independent marked chart points over the prescribed parameter values
give a point of the entire product. This also includes the empty tuple. -/
theorem exists_etaleContactProduct_point [Fintype ι] [DecidableEq ι] {K : Type} [CommRing K]
    (β : B →+* K) (y : ι → A →+* K)
    (compat : ∀ i p, y i (algebraMap (Polynomial k) A p) = β (contactPositionBase (A := A) i p)) :
    ∃ ψ : etaleContactProduct k A ι →+* K, ψ.comp (algebraMap B _) = β ∧
      ∀ i a, ψ (etaleContactPosition i a) = y i a := by
  let := β.toAlgebra
  choose f hf using fun i ↦ contactPullback_point (K := K) (contactPositionBase (k := k) (A := A) i)
    (y i) (compat i)
  let z := PiTensorProduct.productMap f
  refine ⟨z.toRingHom,z.comp_algebraMap,fun i a ↦ ?_⟩
  exact (PiTensorProduct.productMap_singleAlgHom f i _).trans (hf i a)

/-- Chart values and section coefficients can be specified independently
at a single tuple of rational marked points. -/
theorem exists_etaleContactProduct_seed [Fintype ι] [DecidableEq ι]
    (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k) (c : Option ι → k) :
    ∃ ψ : etaleContactProduct k A ι →+* k,
      (∀ a, ψ (algebraMap B _ (C a)) = x a) ∧
      (∀ i a, ψ (etaleContactPosition i a) = y i a) ∧
      ∀ j, ψ (algebraMap B _ (X (Sum.inl j))) = c j := by
  let t := algebraMap (Polynomial k) A Polynomial.X
  let v : Option ι ⊕ ι → k := Sum.elim c (fun i ↦ y i t)
  let β := eval₂Hom x.toRingHom v
  have βc (a : A) : β (C a) = x a := eval₂Hom_C _ _ _
  have βx (j : Option ι ⊕ ι) : β (X j) = v j := eval₂Hom_X' _ _ _
  have compat (i : ι) : (y i).toRingHom.comp (algebraMap (Polynomial k) A) =
      β.comp (contactPositionBase (k := k) (A := A) i) := by
    apply Polynomial.ringHom_ext
    · intro r
      change y i (algebraMap (Polynomial k) A (algebraMap k (Polynomial k) r)) =
        β (Polynomial.aeval (R := k) (X (Sum.inr i) : B) (Polynomial.C r))
      rw [← IsScalarTower.algebraMap_apply, (y i).commutes,Polynomial.aeval_C]
      exact ((βc (algebraMap k A r)).trans (x.commutes r)).symm
    · change y i t = β (Polynomial.aeval (R := k) (X (Sum.inr i) : B) Polynomial.X)
      rw [Polynomial.aeval_X,βx]
      rfl
  obtain ⟨ψ,hβ,hy⟩ := exists_etaleContactProduct_point β (fun i ↦ (y i).toRingHom)
    (fun i p ↦ RingHom.congr_fun (compat i) p)
  exact ⟨ψ,fun a ↦ (RingHom.congr_fun hβ _).trans (βc a),hy,
    fun j ↦ (RingHom.congr_fun hβ _).trans (βx (Sum.inl j))⟩

end DimensionGrowth.CurveInterpolation
