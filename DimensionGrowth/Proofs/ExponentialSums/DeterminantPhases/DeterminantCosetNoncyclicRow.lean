/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFiveAssembly
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicDense
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The complete contribution from invertible displacements and
noncyclic products in level five, on the original rational frequency
line in both determinant forms. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

def determinantLevelFiveNoncyclic {E : Type} [Field E] (H A : Mat E 3) : Prop :=
  H.det≠0 ∧ ¬LinearIndependent E (![1,A*H,(A*H)^2] : Fin 3 → Mat E 3)

def determinantLevelFiveRankTwo {E : Type} [Field E] (H A : Mat E 3) : Prop :=
  H.rank=2 ∧ ((∃ c : E, H*A*H=c • H) ∨ ((A*H).rank≤1 ∧ (A*H).trace=0))

theorem determinantCoset_shiftMatrix_map {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
    (φ : E →ₐ[k] L) (A N : Mat E 3) (t : k) : (A+t • N).map φ=A.map φ+algebraMap k L t • N.map φ := by
  ext i j
  change φ (A i j+t • N i j)=φ (A i j)+algebraMap k L t*φ (N i j)
  simp [Algebra.smul_def]

theorem determinantCoset_levelFiveNoncyclicRow :
    determinantCosetLevelFiveProfile (fun _ _ H A ↦ determinantLevelFiveNoncyclic H A) := by
  obtain ⟨b,finite⟩ := determinantNoncyclic_finiteGeometry
  obtain ⟨c,whole⟩ := determinantNoncyclic_denseGeometry
  refine ⟨b+c,6,?_⟩
  intro k E _ _ _ _ _ _ _ F U N model high degree
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at high; omega
  obtain ⟨φ,V,L,R,inj,base,orth,right,kernel,dual⟩ := determinantCoset_dualProjection F U N model nz degree
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using φ.injective.ne (NeZero.ne (2:E))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using φ.injective.ne (NeZero.ne (3:E))⟩
  have rk : 2≤(N.map φ).rank := high.trans_eq (determinantFrame_rankMap φ.toRingHom N).symm
  obtain ⟨S,cs,ds,fin⟩ := finite (Alg k) V L
  obtain ⟨T,ct,dt,large⟩ := whole (Alg k) V (N.map φ) L R inj rk orth right kernel
  refine ⟨S,T,cs.enlarge (Nat.le_add_right ..),ds,ct.enlarge (Nat.le_add_left ..),dt,?_⟩
  intro z A _ trace
  let ι := algebraMap k (Alg k)
  let w := extendVec ι z
  let h : Vec k 8 := front z
  let ω : Vec k 8 := back z
  let H := U h
  let Hg := H.map φ
  let B (t : k) := A+t • N
  let J := A.map φ*Hg
  let K := N.map φ*Hg
  let C := Finset.univ.filter (fun t : k ↦ determinantLevelFiveNoncyclic H (B t))
  let bad (M : Mat (Alg k) 3) := ¬LinearIndependent (Alg k) (![1,M,M^2] : Fin 3 → Mat (Alg k) 3)
  have geomH : V (extendVec ι h)=Hg := base h
  have coord (t : k) : Fin.append (extendVec ι h) (L ((B t).map φ))=w := by
    rw [dual ω (B t) (determinantCoset_shiftTrace F U N A model ω trace t)]
    exact @Fin.append_castAdd_natAdd 8 8 (Alg k) w
  have point (t : k) (mem : t∈C) : bad ((B t).map φ*Hg) := by
    have mapped := determinantNoncyclic_map φ.toRingHom (B t*H) (Finset.mem_filter.mp mem).2.2
    have prod : (B t*H).map φ=(B t).map φ*Hg := Matrix.ext fun i j ↦ φ.toRingHom.map_matrix_mul (B t) H i j
    exact prod ▸ mapped
  have add (s : Alg k) : (A.map φ+s • N.map φ)*Hg=J+s • K := by simp [J,K,add_mul]
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have positiveS : 0≤(if w∈S then (6:ℝ)*q^4 else 0) := by split_ifs <;> positivity
  have positiveT : 0≤(if w∈T then q^5 else 0) := by split_ifs <;> positivity
  change (C.card:ℝ)*q^5/q≤(if w∈S then (6:ℝ)*q^4 else 0)+(if w∈T then q^5 else 0)
  have weight : (C.card:ℝ)*q^5/q=(C.card:ℝ)*q^4 := by
    rw [show q^5=q^4*q by ring,←mul_assoc,mul_div_cancel_right₀ _ pos.ne']
  rw [weight]
  by_cases hit : C.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact add_nonneg positiveS positiveT
  obtain ⟨t,mem⟩ := hit
  have invert : Hg.det≠0 := by
    have v : Hg.det=φ H.det := (φ.toRingHom.map_det H).symm
    rw [v]
    exact (map_ne_zero φ).mpr (Finset.mem_filter.mp mem).2.1
  by_cases dense : ∀ s : Alg k, bad (J+s • K)
  · have inside := large (extendVec ι h) (A.map φ) (geomH ▸ invert)
      (fun s ↦ geomH ▸ ((add s).symm ▸ dense s))
    rw [dual ω A trace] at inside
    have on : w∈T := (@Fin.append_castAdd_natAdd 8 8 (Alg k) w) ▸ inside
    simp only [on,ite_true]
    have cap : (C.card:ℝ)≤q := Nat.cast_le.mpr C.card_le_univ
    exact (mul_le_mul_of_nonneg_right cap (pow_nonneg pos.le _)).trans
      ((show q*q^4=q^5 by ring).le.trans (le_add_of_nonneg_left positiveS))
  · have cert : ∃ s : Alg k, LinearIndependent (Alg k) (![1,J+s • K,(J+s • K)^2] : Fin 3 → Mat (Alg k) 3) := by
      simpa only [bad,not_forall,not_not] using dense
    have cap := determinantNoncyclic_finiteParameters C ι ι.injective J K (fun r hr ↦ ?_) cert
    case refine_1 =>
      have mapped : (B r).map φ=A.map φ+ι r • N.map φ := determinantCoset_shiftMatrix_map φ A N r
      exact (add (ι r)) ▸ (mapped ▸ point r hr)
    have on := fin (extendVec ι h) ((B t).map φ) (geomH ▸ invert) (geomH ▸ point t mem)
    rw [coord] at on
    simp only [on,ite_true]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast cap : (C.card:ℝ)≤6) (pow_nonneg pos.le _)).trans
      (le_add_of_nonneg_right positiveT)

theorem determinantCosets_of_rankTwoLevelFive (descent : Claim.formsOfDeterminant)
    (estimate : Claim.matrixCorrelation)
    (two : determinantCosetLevelFiveProfile (fun _ _ H A ↦ determinantLevelFiveRankTwo H A)) :
    Claim.determinantCosets := determinantCosets_of_highLevelFive descent estimate
      (determinantCosetLevelFiveProfile_union (fun _ _ _ _ ↦ id) determinantCoset_levelFiveNoncyclicRow two)

end DimensionGrowth
