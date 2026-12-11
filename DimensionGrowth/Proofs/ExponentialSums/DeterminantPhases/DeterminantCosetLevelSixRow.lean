/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantFiniteSixGeometry
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelSixSupport

/-! The complete finite and dense level-six contribution to the
original frequency-coset average, for both determinant forms. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem levelSix_fieldMap {E L : Type} [Field E] [Field L] (φ : E →+* L) (H A : Mat E 3)
    (level : detExceptional 6 H A) : detExceptional 6 (H.map φ) (A.map φ) := by
  have prod (M B : Mat E 3) : (M*B).map φ=M.map φ*B.map φ :=
    Matrix.ext fun i j ↦ φ.map_matrix_mul M B i j
  have vanish (M : Mat E 3) (zero : M=0) : M.map φ=0 := by ext i j; simp [zero,Matrix.map_apply]
  have kill {M B : Mat E 3} (zero : M*B=0) : M.map φ*B.map φ=0 := (prod M B).symm.trans (vanish _ zero)
  have det : (H.map φ).det=φ H.det := (φ.map_det _).symm
  rcases level with z|⟨a,low|left|right⟩|⟨nz,c,eq⟩|⟨hd,left,right⟩
  · exact Or.inl (vanish _ z)
  · exact Or.inr (Or.inl ⟨(determinantFrame_rankMap φ A).trans a,
      Or.inl ((determinantFrame_rankMap φ H).trans low)⟩)
  · exact Or.inr (Or.inl ⟨(determinantFrame_rankMap φ A).trans a,Or.inr (Or.inl (kill left))⟩)
  · exact Or.inr (Or.inl ⟨(determinantFrame_rankMap φ A).trans a,Or.inr (Or.inr (kill right))⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨det ▸ (map_ne_zero_iff φ φ.injective).mpr nz,φ c,?_⟩))
    change A.map φ*H.map φ=φ c • (1 : Mat L 3)
    rw [←prod,eq]
    ext i j
    by_cases ij : i=j
    · subst j
      simp [Matrix.map_apply]
    · simp [Matrix.map_apply,Matrix.one_apply_ne ij]
  · exact Or.inr (Or.inr (Or.inr ⟨det.trans ((congrArg φ hd).trans (map_zero φ)),kill left,kill right⟩))

theorem determinantCoset_levelSixRow :
    ∃ b, ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [NeZero (2:E)] [NeZero (3:E)],
      ∀ (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3),
        matrixPresentation F U N → 2≤N.rank → finrank k E=1 ∨ finrank k E=2 →
        ∃ S T : Set (Vec (Alg k) (8+8)), complexity S b ∧ codimAtLeast S 6 ∧
          complexity T 34 ∧ codimAtLeast T 12 ∧
          ∀ (z : Vec k (8+8)) (A : Mat E 3), front z≠(0 : Vec k 8) →
            (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
            ((Finset.univ.filter (fun t : k ↦ detExceptional 6 (U (front z)) (A+t • N))).card : ℝ)*
              residueSize k^6/residueSize k ≤
              (if extendVec (algebraMap k (Alg k)) z∈S then 3*residueSize k^5 else 0)+
              (if extendVec (algebraMap k (Alg k)) z∈T then residueSize k^6 else 0) := by
  obtain ⟨b,finite⟩ := determinantCoset_finiteSixGeometry
  refine ⟨b,?_⟩
  intro k E _ _ _ _ _ _ _ F U N model rank degree
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at rank; omega
  obtain ⟨T,cT,dT,dense⟩ := determinantCoset_levelSixSupport F U N model rank degree
  obtain ⟨φ,V,inj,base,orth,dual⟩ := determinantSection_traceTransport F U N model nz degree
  let L : Mat (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 8 := {
    toFun := fun A i ↦ (A*V (Pi.single i 1)).trace
    map_add' := by intro A B; funext i; simp [add_mul]
    map_smul' := by intro c A; funext i; simp }
  have high : 2≤(N.map φ).rank := rank.trans_eq (determinantFrame_rankMap φ.toRingHom N).symm
  obtain ⟨S,cS,dS,covers⟩ := finite (Alg k) V L (N.map φ) inj high orth
  refine ⟨S,(T : Set (Vec (Alg k) (8+8))),cS,dS,cT,dT,fun z A nzH trace ↦ ?_⟩
  let ι := algebraMap k (Alg k)
  let h : Vec k 8 := front z
  let ω : Vec k 8 := back z
  let D := Finset.univ.filter (fun t : k ↦ detExceptional 6 (U h) (A+t • N))
  have hits (nonempty : D.Nonempty) : extendVec ι z∈S := by
    obtain ⟨t,ht⟩ := nonempty
    let B := A+t • N
    have recover (x : Vec k 8) : algebraMap k E (dot ω x)=(B*U x).trace := by
      have mem : U x∈Set.range U := ⟨x,rfl⟩
      rw [model.2.1] at mem
      simp only [B,add_mul,Matrix.smul_mul,trace_add,trace_smul,mem.2,smul_zero,add_zero]
      exact trace x
    have functional : L (B.map φ)=extendVec ι ω := by
      funext i
      have test := dual ω B recover (Pi.single i 1)
      change _=extendVec ι ω ⬝ᵥ Pi.single i 1 at test
      change (B.map φ*V (Pi.single i 1)).trace=_
      simpa only [dotProduct_single,mul_one] using test
    have nonzero : extendVec ι h≠0 := fun eq ↦
      nzH (funext fun i ↦ ι.injective ((congrFun eq i).trans (map_zero ι).symm))
    have level := levelSix_fieldMap φ.toRingHom (U h) B (Finset.mem_filter.mp ht).2
    have hv := base h
    have inS := covers (extendVec ι h) (B.map φ) nonzero (hv ▸ level)
    rw [functional] at inS
    exact (show Fin.append (extendVec ι h) (extendVec ι ω)=extendVec ι z from
      @Fin.append_castAdd_natAdd 8 8 (Alg k) (extendVec ι z)) ▸ inS
  have numerical := determinantCoset_levelSixWeight D (extendVec (algebraMap k (Alg k)) z∈T)
    (dense z A nzH trace)
  apply numerical.trans
  refine add_le_add ?_ ?_
  rotate_left
  · simp only [SetLike.mem_coe,le_refl]
  by_cases hit : D.Nonempty
  · have on : extendVec (algebraMap k (Alg k)) z∈S := hits hit
    simp only [hit,on,ite_true,le_refl]
  · simp only [hit,ite_false]
    have qpos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
    split_ifs <;> positivity

end DimensionGrowth
