/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The coordinate presentation specializes TauCeti.RingTheory.WeilRestriction.Basic
to a finite basis in the pinned toolchain.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Extension.Generators
public import TauCeti.RingTheory.Extension.Presentation.Basic
public import TauCeti.Algebra.TensorProduct.Ideal

/-! The finite free Weil restriction of a finitely presented algebra. With étale input
its universal point supplies an étale neighbourhood of any geometric-fibre section. -/
@[expose] public noncomputable section
open Algebra TensorProduct MvPolynomial
namespace DimensionGrowth.EtaleCompactSections.FiniteFreeWeil
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  {n : ℕ} (b : Module.Basis (Fin n) A B)
  {T : Type} [CommRing T] [Algebra A T]

def coord (T : Type) [CommRing T] [Algebra A T] (j : Fin n) (z : B ⊗[A] T) : T :=
  (b.baseChange T).repr (TensorProduct.comm A B T z) j

lemma coord_tmul (j : Fin n) (y : B) (t : T) :
    coord b T j (y ⊗ₜ t) = b.repr y j • t := by simp [coord]

@[simp] lemma coord_zero (j : Fin n) : coord b T j 0 = 0 := by simp [coord]

lemma coord_lTensor {T' : Type} [CommRing T'] [Algebra A T']
    (g : T →ₐ[A] T') (j : Fin n) (z : B ⊗[A] T) :
    coord b T' j (Algebra.TensorProduct.lTensor (S := B) B g z) = g (coord b T j z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [coord_tmul]
  | add x y hx hy => simpa [coord] using congrArg₂ (· + ·) hx hy

lemma sum_tmul_coord (z : B ⊗[A] T) : ∑ j, b j ⊗ₜ coord b T j z = z := by
  apply (TensorProduct.comm A B T).injective
  simpa [coord, TensorProduct.smul_tmul'] using (b.baseChange T).sum_repr (TensorProduct.comm A B T z)

variable {ι σ : Type}

def pt (i : ι) : B ⊗[A] MvPolynomial (ι × Fin n) A :=
  ∑ j, b j ⊗ₜ X (i,j)

def coordsOf (z : ι → B ⊗[A] T) : ι × Fin n → T :=
  fun ij ↦ coord b T ij.2 (z ij.1)

lemma lTensor_aeval_coordsOf_pt (z : ι → B ⊗[A] T) (i : ι) :
    Algebra.TensorProduct.lTensor (S := B) B (aeval (coordsOf b z)) (pt b i) = z i := by
  simp [pt, coordsOf, sum_tmul_coord]
-- The defining relations of the representing algebra. For `(i, k)`: the `k`-th coordinate of
-- `pt b i` is `X (i, k)`, i.e. the vector `X (i, ·)` is fixed by the idempotent
-- `Tⁿ → B ⊗[A] T → Tⁿ`, where `T` is the polynomial ring. For `(r, k)`: the `k`-th coordinate of
-- the relation `r` of `P` evaluated at `pt b` vanishes.
def relation (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B) :
    (ι × Fin n) ⊕ (σ × Fin n) → MvPolynomial (ι × Fin n) A
  | .inl (i, k) => X (i, k) - coord b _ k (pt b i)
  | .inr (r, k) => coord b _ k (aeval (pt b) (P.relation r))

-- The `A`-algebra representing `T ↦ (C →ₐ[B] B ⊗[A] T)` attached to the presentation `P` and the
-- coordinates of the basis: polynomials in the coordinates of the generators of `P`, modulo `relation P b`.
abbrev RepresentingAlgebra (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B) :=
  MvPolynomial (ι × Fin n) A ⧸ Ideal.span (Set.range (relation P b))

lemma aeval_coordsOf_relation (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B)
    (h : C →ₐ[B] B ⊗[A] T) (q : (ι × Fin n) ⊕ (σ × Fin n)) :
    aeval (coordsOf b (h ∘ P.val)) (relation P b q) = 0 := by
  rcases q with ⟨i, k⟩ | ⟨r, k⟩
  · simp [relation, ← coord_lTensor, lTensor_aeval_coordsOf_pt, coordsOf]
  · rw [relation, ← coord_lTensor, comp_aeval_apply]
    simp [lTensor_aeval_coordsOf_pt, ← comp_aeval_apply]

-- The universal point of `RepresentingAlgebra P b`: it sends `P.val i` to the image of `pt b i`.
def universalPointOfPresentation (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B) :
    C →ₐ[B] B ⊗[A] RepresentingAlgebra P b :=
  P.lift
    (fun i ↦ Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A _) (pt b i)) fun r ↦ by
      -- expanded in the coordinates of the basis, the `k`-th coordinate of the relation evaluated at
      -- `pt b` is `relation P b (.inr (r, k))`, which vanishes in the quotient
      rw [← comp_aeval_apply, ← sum_tmul_coord b (Algebra.TensorProduct.lTensor _ _ _)]
      simp [coord_lTensor, ← relation.eq_2]

variable (T) in
-- The universal property of `RepresentingAlgebra P b`.
def homEquivOfPresentation (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B) :
    (RepresentingAlgebra P b →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T) where
  toFun g := (Algebra.TensorProduct.lTensor B g).comp (universalPointOfPresentation P b)
  invFun h := Ideal.Quotient.liftₐ _ (aeval (coordsOf b (h ∘ P.val))) fun _ ha ↦
    RingHom.mem_ker.1 (Ideal.span_le.2 (Set.range_subset_iff.2 (aeval_coordsOf_relation P b h)) ha)
  left_inv g := Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by
    -- the relation `.inl (i, j)` identifies `X (i, j)` with the `j`-th coordinate of `pt b i`
    have hrel : Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation P b))) (X (i, j)) =
        Ideal.Quotient.mkₐ A _ (coord b _ j (pt b i)) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨.inl (i, j), rfl⟩)
    rw [Ideal.Quotient.liftₐ_comp, aeval_X, AlgHom.comp_apply, hrel, ← coord_lTensor]
    simp [coordsOf, universalPointOfPresentation, Presentation.lift_val, coord_lTensor]
  right_inv h := P.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, universalPointOfPresentation, Presentation.lift_val,
      ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp, Ideal.Quotient.liftₐ_comp]
    exact lTensor_aeval_coordsOf_pt b _ i

lemma homEquivOfPresentation_apply (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B)
    (g : RepresentingAlgebra P b →ₐ[A] T) :
    homEquivOfPresentation T P b g =
      (Algebra.TensorProduct.lTensor B g).comp (universalPointOfPresentation P b) := (rfl)

lemma homEquivOfPresentation_comp (P : Presentation B C ι σ) (b : Module.Basis (Fin n) A B)
    {T' : Type} [CommRing T'] [Algebra A T']
    (g : RepresentingAlgebra P b →ₐ[A] T) (h : T →ₐ[A] T') :
    homEquivOfPresentation T' P b (h.comp g) =
      (Algebra.TensorProduct.lTensor B h).comp (homEquivOfPresentation T P b g) := by
  simp [homEquivOfPresentation_apply, Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc]


variable {P : Presentation B C ι σ}

instance [Finite ι] [Finite σ] : FinitePresentation A (RepresentingAlgebra P b) :=
  FinitePresentation.quotient <| Submodule.fg_span <| Set.finite_range _

instance [FormallySmooth B C] : FormallySmooth A (RepresentingAlgebra P b) := by
  refine FormallySmooth.of_comp_surjective fun T _ _ I hI f ↦ ?_
  let q := Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A I)
  have hq : Function.Surjective q := LinearMap.lTensor_surjective B Ideal.Quotient.mk_surjective
  have hqker : RingHom.ker q = Ideal.rightTensorIdeal A B I :=
    Ideal.ker_tensorProduct_map_id_quotient (R := A) (A := B) I
  have hker : RingHom.ker q ^ 2 = ⊥ := by
    rw [hqker, Ideal.rightTensorIdeal_def, ← Ideal.map_pow, hI, Ideal.map_bot]
  let g := FormallySmooth.liftOfSurjective (homEquivOfPresentation (T ⧸ I) P b f) q hq ⟨2,hker⟩
  refine ⟨(homEquivOfPresentation T P b).symm g, ?_⟩
  apply (homEquivOfPresentation (T ⧸ I) P b).injective
  rw [homEquivOfPresentation_comp, Equiv.apply_symm_apply]
  exact FormallySmooth.comp_liftOfSurjective _ q hq ⟨2,hker⟩

instance [FormallyUnramified B C] : FormallyUnramified A (RepresentingAlgebra P b) := by
  rw [FormallyUnramified.iff_comp_injective]
  intro T _ _ I hI f g h
  let q := Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A I)
  have hker_eq : RingHom.ker q.toRingHom = Ideal.rightTensorIdeal A B I :=
    Ideal.ker_tensorProduct_map_id_quotient (R := A) (A := B) I
  have hker : RingHom.ker q.toRingHom ^ 2 = ⊥ := by
    rw [hker_eq, Ideal.rightTensorIdeal_def, ← Ideal.map_pow, hI, Ideal.map_bot]
  apply (homEquivOfPresentation T P b).injective
  refine FormallyUnramified.lift_unique' q ⟨2,hker⟩ _ _ ?_
  rw [← homEquivOfPresentation_comp, ← homEquivOfPresentation_comp, h]

instance [Finite ι] [Finite σ] [Etale B C] : Etale A (RepresentingAlgebra P b) where
  formallyEtale := .of_formallyUnramified_and_formallySmooth

end DimensionGrowth.EtaleCompactSections.FiniteFreeWeil
