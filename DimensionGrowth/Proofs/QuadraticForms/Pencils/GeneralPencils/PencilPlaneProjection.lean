/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilKernelShifts
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths

/-! Two original coordinate columns for the pencil. Their adjugate
projects onto the common zero space, fixes that space up to its
determinant, and annihilates both pivot columns. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix NumberField
namespace DimensionGrowth

variable {k : Type} [Field k]

def pencilFreeCoordinates (σ : Equiv.Perm (Fin 9)) : Vec k 9 →ₗ[k] Vec k 7 :=
  LinearMap.pi fun i ↦ LinearMap.proj (σ (i.castAdd 2))

def pencilFreeLift (σ : Equiv.Perm (Fin 9)) : Vec k 7 →ₗ[k] Vec k 9 where
  toFun u := Fin.append u (0 : Vec k 2) ∘ σ.symm
  map_add' u v := by ext i; obtain ⟨j,rfl⟩ := σ.surjective i; cases j using Fin.addCases (m := 7) (n := 2) <;> simp
  map_smul' a u := by ext i; obtain ⟨j,rfl⟩ := σ.surjective i; cases j using Fin.addCases (m := 7) (n := 2) <;> simp

/-- Subtract both normal coordinates after clearing the pivot determinant. -/
def pencilProjection (Z : Vec k 9 →ₗ[k] Vec k 4) (δ : k) (a b : Vec k 9) : Vec k 9 →ₗ[k] Vec k 9 :=
  δ • LinearMap.id - ((LinearMap.proj 0).comp Z).smulRight a - ((LinearMap.proj 1).comp Z).smulRight b

theorem pencilProjection_apply (Z : Vec k 9 →ₗ[k] Vec k 4) (δ : k) (a b x : Vec k 9) :
    pencilProjection Z δ a b x = δ • x - Z x 0 • a - Z x 1 • b := rfl

/-- All pivot vectors and their determinant have polynomial house before
the slope is chosen. The remaining seven coordinates determine the
projected vector, including its middle two light coordinates. -/
theorem pencilProjection_frame {K : Type} [Field K] [NumberField K]
    (Z : Vec K 9 →ₗ[K] Vec K 4) (onto : Function.Surjective Z) {H : ℝ} (unit : 1 ≤ H)
    (rows : Z '' integralBox K 9 1 ⊆ rectBox (fun _ ↦ H)) :
    ∃ (σ : Equiv.Perm (Fin 9)) (δ : K) (a b : Vec K 9), δ ≠ 0 ∧ HouseBound δ (2*H^2) ∧
      (∀ j, HouseBound (a j) (2*H) ∧ HouseBound (b j) (2*H)) ∧
      Z a 0 = δ ∧ Z a 1 = 0 ∧ Z b 0 = 0 ∧ Z b 1 = δ ∧
      ∀ x, pencilProjection Z δ a b x =
        pencilProjection Z δ a b (pencilFreeLift σ (pencilFreeCoordinates σ x)) := by
  classical
  let N : Vec K 9 →ₗ[K] Vec K 2 := LinearMap.pi fun i : Fin 2 ↦ (LinearMap.proj (i.castAdd 2)).comp Z
  have sur : Function.Surjective N.toMatrix'.mulVec := fun u ↦ by
    obtain ⟨x,hx⟩ := onto (Fin.append u (0 : Vec K 2))
    refine ⟨x,(N.toMatrix'_mulVec x).trans ?_⟩
    ext i; simp [N,hx]
  have ind : LinearIndependent K N.toMatrix'.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Matrix.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  obtain ⟨c,minor⟩ := some_minor_ne_zero N.toMatrix' ind
  have inj : Function.Injective c := fun i j eq ↦ by
    by_contra ne
    exact minor (Matrix.det_zero_of_column_eq ne (fun _ ↦ by simp [eq]))
  obtain ⟨σ,perm⟩ := Equiv.Perm.exists_extending_pair (Fin.natAdd 7) c (Fin.natAdd_injective ..) inj
  let ep : Vec K 9 := Pi.single (c 0) (1:K)
  let eq : Vec K 9 := Pi.single (c 1) (1:K)
  let δ := Z ep 0*Z eq 1-Z eq 0*Z ep 1
  let a := Z eq 1 • ep-Z ep 1 • eq
  let b := Z ep 0 • eq-Z eq 0 • ep
  have nz : δ ≠ 0 := by
    change (N.toMatrix'.submatrix id c).det ≠ 0 at minor
    rw [Matrix.det_fin_two] at minor
    exact minor
  have axis (j : Fin 9) : Pi.single j (1:K) ∈ integralBox K 9 1 := by
    constructor
    · intro i; by_cases h : i=j <;> simp [h,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
    · intro i v; by_cases h : i=j <;> simp [h,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
  have entry (j : Fin 9) (i : Fin 4) := HouseBound.of_width (rows ⟨_,axis j,rfl⟩ i) unit
  have axisB (j i : Fin 9) : HouseBound ((Pi.single j (1:K) : Vec K 9) i) 1 :=
    HouseBound.of_width ⟨(axis j).1 i,(axis j).2 i⟩ le_rfl
  have delta : HouseBound δ (2*H^2) := ((entry (c 0) 0).mul (entry (c 1) 1)).sub
    ((entry (c 1) 0).mul (entry (c 0) 1)) |>.mono (by ring_nf; rfl)
  have small (x y : K) (h : HouseBound x H) (g : HouseBound y H) (i j r : Fin 9) :
      HouseBound ((x • Pi.single i (1:K)-y • Pi.single j (1:K) : Vec K 9) r) (2*H) := by
    change HouseBound (x*(Pi.single i (1:K) : Vec K 9) r-y*(Pi.single j (1:K) : Vec K 9) r) _
    exact ((h.mul (axisB i r)).sub (g.mul (axisB j r))).mono (by linarith)
  refine ⟨σ,δ,a,b,nz,delta,fun j ↦ ⟨small _ _ (entry _ _) (entry _ _) _ _ j,small _ _ (entry _ _) (entry _ _) _ _ j⟩,
    ?_,?_,?_,?_,?_⟩
  · simp [a,δ]; ring
  · simp [a]; ring
  · simp [b]; ring
  · simp [b,δ]
  intro x
  let P := pencilProjection Z δ a b
  have killp : P ep = 0 := by
    rw [show P ep = _ from pencilProjection_apply ..]
    ext i; simp [a,b,δ,Pi.sub_apply,Pi.smul_apply]; ring
  have killq : P eq = 0 := by
    rw [show P eq = _ from pencilProjection_apply ..]
    ext i; simp [a,b,δ,Pi.sub_apply,Pi.smul_apply]; ring
  have split : x = pencilFreeLift σ (pencilFreeCoordinates σ x) + x (c 0) • ep + x (c 1) • eq := by
    have diff : c 0 ≠ c 1 := inj.ne (by decide)
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    cases j using Fin.addCases (m := 7) (n := 2) with
    | left j =>
      have dis (l : Fin 2) : σ (j.castAdd 2) ≠ c l := by
        rw [← perm]
        apply σ.injective.ne
        intro h
        have bad := congrArg Fin.val h
        change j.val = 7+l.val at bad
        omega
      simp [pencilFreeLift,pencilFreeCoordinates,ep,eq,Pi.single_eq_of_ne,dis]
    | right l =>
      have zero : pencilFreeLift σ (pencilFreeCoordinates σ x) (σ (Fin.natAdd 7 l)) = 0 := by
        simp [pencilFreeLift,-Fin.natAdd_eq_addNat]
      have zeroC : pencilFreeLift σ (pencilFreeCoordinates σ x) (c l) = 0 := (perm l) ▸ zero
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,perm,zeroC,zero_add]
      fin_cases l <;> simp [ep,eq,Pi.single_eq_of_ne,diff,diff.symm]
  exact (congrArg P split).trans (by rw [map_add,map_add,map_smul,map_smul,killp,killq,smul_zero,smul_zero,add_zero,add_zero])

def pencilMiddleMap (Z : Vec k 9 →ₗ[k] Vec k 4) : Vec k 9 →ₗ[k] Vec k 2 :=
  LinearMap.pi fun i : Fin 2 ↦ (LinearMap.proj (Fin.natAdd 2 i)).comp Z

/-- Surjectivity of the projected middle coordinates guarantees that the
exceptional parameter equation is proper after passing to seven axes. -/
theorem pencilProjection_middleSurjective (Z : Vec k 9 →ₗ[k] Vec k 4) (onto : Function.Surjective Z)
    (σ : Equiv.Perm (Fin 9)) (δ β : k) (nd : δ ≠ 0) (nb : β ≠ 0) (a b : Vec k 9)
    (free : ∀ x, pencilProjection Z δ a b x = pencilProjection Z δ a b (pencilFreeLift σ (pencilFreeCoordinates σ x))) :
    Function.Surjective (β • (pencilMiddleMap Z).comp ((pencilProjection Z δ a b).comp (pencilFreeLift σ))) := by
  intro m
  obtain ⟨p,hp⟩ := onto (Fin.append (0 : Vec k 2) ((β*δ)⁻¹ • m))
  refine ⟨pencilFreeCoordinates σ p,?_⟩
  change β • pencilMiddleMap Z (pencilProjection Z δ a b (pencilFreeLift σ (pencilFreeCoordinates σ p))) = m
  rw [← free,pencilProjection_apply,hp]
  have at0 : (Fin.append (0 : Vec k 2) ((β*δ)⁻¹ • m)) 0 = 0 := rfl
  have at1 : (Fin.append (0 : Vec k 2) ((β*δ)⁻¹ • m)) 1 = 0 := rfl
  simp only [at0,at1,zero_smul,sub_zero,map_smul,smul_smul]
  have mid : pencilMiddleMap Z p = (β*δ)⁻¹ • m := by ext i; simp [pencilMiddleMap,hp,-Fin.natAdd_eq_addNat]
  rw [mid,smul_inv_smul₀ (mul_ne_zero nb nd)]

end DimensionGrowth
