/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightHomSpectrum

/-! Frobenius on the geometric coinvariants of the tensor of a constant
arithmetic representation and an arbitrary local system. -/
public noncomputable section
open Matrix Representation Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

section Coordinates
variable {E : Type*} [Field E] {a b : ℕ}
private def slice (i : Fin a) : (Fin (a*b) → E) →ₗ[E] (Fin b → E) :=
  LinearMap.pi fun t ↦ LinearMap.proj (finProdFinEquiv (i,t))

private def insert (i : Fin a) : (Fin b → E) →ₗ[E] (Fin (a*b) → E) :=
  LinearMap.pi fun t ↦ LinearMap.proj (finProdFinEquiv.symm t).2 ∘ₗ
    LinearMap.proj (finProdFinEquiv.symm t).1 ∘ₗ
      LinearMap.single E (fun _ : Fin a ↦ Fin b → E) i

private theorem slice_insert (i j : Fin a) (v : Fin b → E) :
    slice j (insert i v) = if i = j then v else 0 := by
  funext t
  change ((Pi.single i v : Fin a → Fin b → E) (finProdFinEquiv.symm (finProdFinEquiv (j,t))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (j,t))).2 = _
  rw [Equiv.symm_apply_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h]

private theorem slice_ext {v w : Fin (a*b) → E} (h : ∀ i : Fin a, slice i v = slice i w) : v = w := by
  ext j
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact congrFun (h i) t

variable {G : Type*} [Group G] (c : G →* GL (Fin a) E) (σ : G →* GL (Fin b) E)
local notation "T" => kroneckerRepresentation c σ

private theorem slice_action (g : G) (i : Fin a) (v : Fin (a*b) → E) :
    slice i (matrixRepresentation (T) g v) =
      ∑ j : Fin a, (c g).val i j • matrixRepresentation σ g (slice j v) := by
  funext t
  change ((T g).val *ᵥ v) (finProdFinEquiv (i,t)) = _
  rw [kroneckerRepresentation_val]
  simp only [Matrix.mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Matrix.kroneckerMap_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    matrixRepresentation_apply]
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t' _
  simp [slice,mul_assoc]

variable (H : Subgroup G) (constantOn : ∀ h ∈ H, c h = 1)
local notation "Q" ρ:arg => Coinvariants ((matrixRepresentation ρ).comp H.subtype)
local notation "mkQ" ρ:arg => Coinvariants.mk ((matrixRepresentation ρ).comp H.subtype)
local notation "F" ρ:arg g:arg => coinvariantsFrobenius H ρ g

include constantOn in
private theorem slice_geometric (h : H) (i : Fin a) (v : Fin (a*b) → E) :
    slice i (matrixRepresentation (T) h v) = matrixRepresentation σ h (slice i v) := by
  rw [slice_action,constantOn h h.property,Units.val_one]
  simp [Matrix.one_apply]

include constantOn in
private def quotientSlice (i : Fin a) : (Q (T)) →ₗ[E] (Q σ) :=
  Coinvariants.map _ _ ⟨slice i,fun h ↦ LinearMap.ext (slice_geometric c σ H constantOn h i)⟩

include constantOn in
private def quotientInsert (i : Fin a) : (Q σ) →ₗ[E] (Q (T)) :=
  Coinvariants.map _ _ ⟨insert i,fun h ↦ LinearMap.ext fun v ↦ by
    apply slice_ext
    intro j
    change slice j (insert i (matrixRepresentation σ h v)) = slice j (matrixRepresentation (T) h (insert i v))
    rw [slice_geometric c σ H constantOn,slice_insert,slice_insert]
    split_ifs <;> simp⟩

private theorem sum_insert_slice (v : Fin (a*b) → E) :
    (∑ i : Fin a, insert i (slice i v)) = v := by
  apply slice_ext
  intro j
  rw [map_sum]
  simp [slice_insert]

private theorem quotient_decomposition :
    (∑ i : Fin a, (quotientInsert c σ H constantOn i) ∘ₗ (quotientSlice c σ H constantOn i)) = LinearMap.id := by
  apply Coinvariants.hom_ext
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.id_apply]
  change (∑ i : Fin a, (mkQ (T)) (insert i (slice i v))) = (mkQ (T)) v
  rw [← map_sum,sum_insert_slice]

variable [H.Normal]

private theorem quotient_diagonal (g : G) (i : Fin a) :
    (quotientSlice c σ H constantOn i) ∘ₗ (F (T) g) ∘ₗ (quotientInsert c σ H constantOn i) =
      ((c g).val i i) • (F σ g) := by
  apply Coinvariants.hom_ext
  apply LinearMap.ext
  intro v
  change (mkQ σ) (slice i (matrixRepresentation (T) g (insert i v))) =
    ((c g).val i i) • (mkQ σ) (matrixRepresentation σ g v)
  rw [slice_action]
  simp [slice_insert,apply_ite]

private theorem action_pow (σ : G →* GL (Fin b) E) (g : G) (m : ℕ) : (F σ g)^m = F σ (g^m) := by
  induction m with
  | zero =>
    apply Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    change (mkQ σ) v = (mkQ σ) (matrixRepresentation σ (g^0) v)
    simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    apply Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    change (mkQ σ) (matrixRepresentation σ (g^n) (matrixRepresentation σ g v)) =
      (mkQ σ) (matrixRepresentation σ (g^n*g) v)
    rw [map_mul]
    rfl

include constantOn in
/-- The trace of every power on the geometric coinvariants of a tensor
with a geometrically constant system factors over its coefficient field. -/
theorem constantTensor_coinvariantTracePowers (g : G) (m : ℕ) :
    LinearMap.trace E _ ((F (T) g)^m) =
      (((c g).val)^m).trace * LinearMap.trace E _ ((F σ g)^m) := by
  rw [action_pow H,action_pow H,← Units.val_pow_eq_pow_val,← map_pow]
  let f := F (T) (g^m)
  change LinearMap.trace E _ f = _
  let P := fun i ↦ (quotientInsert c σ H constantOn i) ∘ₗ (quotientSlice c σ H constantOn i)
  have dist : (∑ i, P i) ∘ₗ f = ∑ i, (P i) ∘ₗ f := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply,LinearMap.sum_apply]
  rw [← LinearMap.id_comp f,← quotient_decomposition c σ H constantOn,dist,map_sum]
  dsimp only [P]
  rw [Matrix.trace,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_assoc,LinearMap.trace_comp_comm',LinearMap.comp_assoc]
  rw [show (quotientSlice c σ H constantOn i) ∘ₗ f ∘ₗ (quotientInsert c σ H constantOn i) =
       ((c (g^m)).val i i) • (F σ (g^m)) from quotient_diagonal c σ H constantOn _ i,map_smul]
  rfl

end Coordinates

end DimensionGrowth
